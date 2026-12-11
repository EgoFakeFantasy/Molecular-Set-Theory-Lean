import MST.ParallelExample

/-! A finite connected-component algorithm for coends. Process each
generating slide exactly once, merging the current classes of its ends.
The certificate of correctness does not use decidability of the quotient. -/

namespace MST.Coend
namespace Merge
variable {A : Type u} [DecidableEq A]

def merge (p : A → A) (e : A × A) (x : A) :=
  if p x = p e.1 then p e.2 else p x
def scan (p : A → A) : List (A × A) → A → A
 | [] => p
 | e::es => scan (merge p e) es

theorem stable (p : A → A) (es : List (A × A)) {x y} (h : p x = p y) :
    scan p es x = scan p es y := by
  induction es generalizing p with
  | nil => exact h
  | cons e es ih => exact ih _ (by simp [merge,h])

theorem joins (p : A → A) (es : List (A × A)) (e) (h : e ∈ es) :
    scan p es e.1 = scan p es e.2 := by
  induction es generalizing p with
  | nil => contradiction
  | cons d ds ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · rw [scan]; apply stable; simp [merge]
    · exact ih _ hm

variable (R : A → A → Prop)

theorem faithful (es : List (A × A)) (ok : ∀ e ∈ es, R e.1 e.2) (p : A → A)
    (init : ∀ x, Quot.mk R (p x) = Quot.mk R x) (x : A) :
    Quot.mk R (scan p es x) = Quot.mk R x := by
  induction es generalizing p with
  | nil => exact init _
  | cons d ds ih =>
    apply ih (fun e he => ok e (List.mem_cons_of_mem _ he))
    intro y
    unfold merge
    split
    · rename_i h
      calc Quot.mk R (p d.2) = Quot.mk R d.2 := init _
           _ = Quot.mk R d.1 := (Quot.sound (ok d (by simp))).symm
           _ = Quot.mk R (p y) := by rw [h,init]
           _ = Quot.mk R y := init _
    · exact init _

theorem correct (es : List (A × A)) (exactly : ∀ x y, (x,y) ∈ es ↔ R x y) (x y : A) :
    scan id es x = scan id es y ↔ Quot.mk R x = Quot.mk R y := by
  constructor
  · have f := faithful R es (fun e he => (exactly _ _).1 he) id (fun _ => rfl)
    intro h
    exact (f x).symm.trans ((congrArg (Quot.mk R) h).trans (f y))
  · let q : Quot R → A := Quot.lift (scan id es)
      (fun a b h => joins id es (a,b) ((exactly a b).2 h))
    exact fun h => congrArg q h
end Merge
variable {O : Type u} {C : Cat O} (Q : Act C) (P : Pre C)

structure Tables where
  objects : List O
  arrows : ∀ a b, List (C.Hom a b)
  left : ∀ a, List (P.obj a)
  right : ∀ a, List (Q.carrier a)
  allO : ∀ a, a ∈ objects
  allH : ∀ a b f, f ∈ arrows a b
  allL : ∀ a p, p ∈ left a
  allR : ∀ a z, z ∈ right a

variable {Q P} (T : Tables Q P)

def slides : List (Cell Q P × Cell Q P) :=
  T.objects.flatMap fun a => T.objects.flatMap fun b =>
    (T.arrows a b).flatMap fun f => (T.left b).flatMap fun p =>
      (T.right a).map fun z => (⟨a,P.pull f p,z⟩,⟨b,p,Q.map f z⟩)

theorem slides_iff (x y : Cell Q P) : (x,y) ∈ slides T ↔ Slide Q P x y := by
  simp only [slides,List.mem_flatMap,List.mem_map,T.allO,T.allH,T.allL,T.allR,
    true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨a,b,f,p,z,rfl,rfl⟩
    exact .edge f p z
  · rintro ⟨f,p,z⟩
    exact ⟨_,_,f,p,z,rfl,rfl⟩

variable [DecidableEq (Cell Q P)]
def sameClass (x y : Cell Q P) : Bool :=
  decide (Merge.scan id (slides T) x = Merge.scan id (slides T) y)
theorem sameClass_correct (x y : Cell Q P) :
    sameClass T x y = true ↔ Quot.mk (Slide Q P) x = Quot.mk (Slide Q P) y := by
  rw [sameClass,decide_eq_true_eq]
  exact Merge.correct _ _ (slides_iff T) _ _
end MST.Coend

namespace MST.Parallel
open Coend
def homTable : (a b : Bool) → List (H a b)
  | false,false => [()]
  | true,true => [()]
  | false,true => [false,true]
  | true,false => []
def xTable : (a : Bool) → List (X a)
  | false => [false,true]
  | true => [none,some false,some true]
def ptTables : Tables Q pt where
  objects := [false,true]
  arrows := homTable
  left _ := [()]
  right := xTable
  allO := by intro a; cases a <;> decide
  allH := by intro a b x; cases a <;> cases b <;> cases x <;> decide
  allL := by intro a x; cases x; cases a <;> decide
  allR := by
    intro a x
    cases a
    · cases x <;> decide
    · cases x with
      | none => decide
      | some b => cases b <;> decide

def repTables (t : Bool) : Tables Q (Yoneda.y C t) where
  objects := ptTables.objects
  arrows := homTable
  left a := homTable a t
  right := xTable
  allO := ptTables.allO
  allH := ptTables.allH
  allL a := ptTables.allH a t
  allR := ptTables.allR

instance : DecidableEq (Cell Q pt) := inferInstanceAs (DecidableEq CellP)
instance (t : Bool) : DecidableEq (Cell Q (Yoneda.y C t)) :=
  inferInstanceAs (DecidableEq (CellY t))

#guard pointCount.slots.all fun x => pointCount.slots.all fun y => sameClass ptTables x y
#guard oneCount.slots.all fun x => oneCount.slots.all fun y =>
  sameClass (repTables true) x y == decide (action (a:=x.1) (b:=true) x.2.1 x.2.2 =
    action (a:=y.1) (b:=true) y.2.1 y.2.2)
#guard zeroCount.slots.all fun x => zeroCount.slots.all fun y =>
  sameClass (repTables false) x y == decide (x = y)
end MST.Parallel
