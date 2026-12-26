import MSTMath.Separators
import MST.Future
import Mathlib.Data.Fintype.Sigma

/-! Multi-sorted O8. Undefined letters act as identity at other sorts;
they can always be deleted, and no extra state or block is introduced. -/
namespace MST.Sorted

structure Alphabet {O : Type u} (C : Cat O) (I : Type v) where
  src : I → O
  tgt : I → O
  gen : ∀ i, C.Hom (src i) (tgt i)

variable {O I : Type*} {C : Cat O} (A : Alphabet C I) (F : Act C)
variable {Lab : O → Type*} {Val : {a : O} → Lab a → Type*}
variable (o : (a : O) → (j : Lab a) → F.carrier a → Val j)

inductive Written : ∀ {a b}, List I → C.Hom a b → Prop
  | nil (a) : Written [] (C.id a)
  | cons (i : I) {b w} {g : C.Hom (A.tgt i) b} :
      Written w g → Written (i::w) (C.comp (A.gen i) g)

def Generates : Prop := ∀ {a b} (f : C.Hom a b), ∃ w, Written A w f
abbrev State := (a : O) × F.carrier a
abbrev Reading := (a : O) × ((j : Lab a) → Val j)
def see (x : State F) : Reading (Lab:=Lab) (Val:=Val) := ⟨x.1,fun j => o _ j x.2⟩

variable [DecidableEq O]
def step (i : I) (x : State F) : State F :=
  if e : x.1 = A.src i then ⟨A.tgt i, F.map (A.gen i) (e ▸ x.2)⟩ else x

open Refinement

@[simp] theorem right_sort (i : I) (x : F.carrier (A.src i)) :
    step A F i ⟨A.src i,x⟩ = ⟨A.tgt i,F.map (A.gen i) x⟩ := by simp [step]

theorem run {a b w} {f : C.Hom a b} (h : Written A w f) (x : F.carrier a) :
    execute (step A F) ⟨a,x⟩ w = ⟨b,F.map f x⟩ := by
  induction h with
  | nil a => rw [execute,F.map_id]
  | cons i _ ih => rw [execute,right_sort,ih,F.map_comp]

theorem legalize (a : O) (w : List I) :
    ∃ (b : O) (f : C.Hom a b) (v : List I), Written A v f ∧ v.length ≤ w.length ∧
    ∀ x, execute (step A F) ⟨a,x⟩ w = (⟨b,F.map f x⟩ : State F) := by
  induction w generalizing a with
  | nil => exact ⟨a,C.id a,[],.nil _,le_rfl,fun x => by rw [execute,F.map_id]⟩
  | cons i w ih =>
    by_cases e : a = A.src i
    · subst a
      obtain ⟨b,f,v,hv,hl,h⟩ := ih (A.tgt i)
      exact ⟨b,C.comp (A.gen i) f,i::v,.cons i hv,Nat.succ_le_succ hl,
        fun x => by rw [execute,right_sort,h,F.map_comp]⟩
    · obtain ⟨b,f,v,hv,hl,h⟩ := ih a
      exact ⟨b,f,v,hv,Nat.le.step hl,fun x => by
        rw [execute,show step A F i ⟨a,x⟩ = ⟨a,x⟩ from dite_eq_right e,h]⟩

omit [DecidableEq O] in
theorem see_iff {a} {x y : F.carrier a} :
    see F o ⟨a,x⟩ = see F o ⟨a,y⟩ ↔ ∀ j, o a j x = o a j y := by
  simp [see,funext_iff]

theorem all_words (gen : Generates A) {a} (x y : F.carrier a) :
    (∀ w, see F o (execute (step A F) ⟨a,x⟩ w) =
      see F o (execute (step A F) ⟨a,y⟩ w)) ↔ Future.Agree F o a x y := by
  constructor
  · intro h b f j
    obtain ⟨w,t⟩ := gen f
    have p := h w; rw [run A F t,run A F t] at p
    exact (see_iff F o).1 p j
  · intro h w
    obtain ⟨b,f,_,_,_,p⟩ := legalize A F a w
    rw [p,p,see_iff]
    exact h b f

theorem O8_sorted [Finite (State F)] (gen : Generates A) {a} (x y : F.carrier a) :
    (eqv (step A F) (see F o) (Nat.card (State F) - blockCount (step A F) (see F o) 0)).r
      ⟨a,x⟩ ⟨a,y⟩ ↔ Future.Agree F o a x y :=
  (O8 _ _ _ _).trans (all_words A F o gen x y)

theorem short_legal_word [Finite (State F)] (gen : Generates A)
    {a} {x y : F.carrier a} (ne : ¬ Future.Agree F o a x y) :
    ∃ (b : O) (f : C.Hom a b) (v : List I) (j : Lab b),
      Written A v f ∧ v.length ≤ Nat.card (State F) - blockCount (step A F) (see F o) 0 ∧
      o b j (F.map f x) ≠ o b j (F.map f y) := by
  by_contra h
  apply ne
  apply (O8_sorted A F o gen x y).1
  intro w hw
  obtain ⟨b,f,v,hv,l,p⟩ := legalize A F a w
  rw [p,p,see_iff]
  intro j
  exact Classical.byContradiction fun hn => h ⟨b,f,v,j,hv,l.trans hw,hn⟩

def localRel (a : O) : Setoid (F.carrier a) :=
  Setoid.ker (fun x j => o a j x)

def localClasses := (a : O) × Quotient (localRel F o a)

def pack (x : State F) : localClasses F o := ⟨x.1,Quotient.mk _ x.2⟩

theorem pack_iff (x y : State F) :
    pack F o x = pack F o y ↔ (eqv (step A F) (see F o) 0).r x y := by
  rw [zero]
  cases x with | mk a x =>
    cases y with | mk b y =>
      by_cases h : a = b
      · subst b
        rw [see_iff]
        simp [pack,localClasses]
        exact ⟨fun e => congrFun (show (fun j => o _ j x) = (fun j => o _ j y)
          from Quotient.exact e), fun e => @Quotient.sound _ (localRel F o a) x y (funext e)⟩
      · simp [see,pack,localClasses,h]

def blocks : Quotient (eqv (step A F) (see F o) 0) ≃ localClasses F o where
  toFun := Quotient.lift (pack F o) (fun _ _ h => (pack_iff A F o _ _).2 h)
  invFun x := Quotient.lift (fun y => Quotient.mk _ ⟨x.1,y⟩)
    (fun y z e => Quotient.sound ((zero _ _ _ _).2 ((see_iff F o).2
      (fun j => congrFun (show (fun j => o _ j y) = (fun j => o _ j z) from e) j)))) x.2
  left_inv x := Quotient.inductionOn x fun _ => rfl
  right_inv := by
    rintro ⟨a,t⟩
    induction t using Quotient.inductionOn with | _ => rfl

theorem initial_count [Fintype O] [∀ a, Fintype (F.carrier a)] :
    blockCount (step A F) (see F o) 0 = ∑ a, Nat.card (Quotient (localRel F o a)) := by
  classical
  rw [blockCount,Nat.card_congr (blocks A F o)]
  simp [localClasses,Nat.card_eq_fintype_card,Fintype.card_sigma]

omit [DecidableEq O] in
theorem total_count [Fintype O] [∀ a, Fintype (F.carrier a)] :
    Nat.card (State F) = ∑ a, Nat.card (F.carrier a) := by
  simp [State,Nat.card_eq_fintype_card,Fintype.card_sigma]

theorem sorted_check [Fintype (State F)] [DecidableEq (Reading (Lab:=Lab) (Val:=Val))]
    (gen : Generates A) (letters : List I) (complete : ∀ i, i ∈ letters)
    {a} (x y : F.carrier a) :
    separate (step A F) (see F o) letters ⟨a,x⟩ ⟨a,y⟩ = none ↔ Future.Agree F o a x y :=
  (separate_correct _ _ _ complete _ _).trans (all_words A F o gen x y)
end MST.Sorted
