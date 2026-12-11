import MST.Population
import MST.Selector
import MST.Future
import MST.Events

/-! The algebra of states, the image factorization, and two boundary tests. -/
namespace MST
namespace Population
variable {U : Type u} {S : Type v} (P : Population U S)

structure BooleanExpansion where
  top : S
  neg : S → S
  mem_top : ∀ x, P.mem x top
  mem_neg : ∀ s x, P.mem x (neg s) ↔ ¬ P.mem x s

noncomputable def boolean {n : Nat} (c : Capacity U n) : P.BooleanExpansion where
  top := (P.M1 c).invFun (fun _ => True)
  neg s := (P.M1 c).invFun (fun x => ¬P.mem x s)
  mem_top x := Eq.mpr (congrFun ((P.M1 c).rightInv (fun _ => True)) x) trivial
  mem_neg s x := Iff.of_eq (congrFun ((P.M1 c).rightInv (fun y => ¬ P.mem y s)) x)

theorem boolean_unique (A B : P.BooleanExpansion) : A = B := by
  have t : A.top = B.top := P.ext fun x => ⟨fun _ => B.mem_top x, fun _ => A.mem_top x⟩
  have n : A.neg = B.neg := funext fun s => P.ext fun x =>
    (A.mem_neg s x).trans (B.mem_neg s x).symm
  cases A; cases B; simp_all

variable {P} (A : P.BooleanExpansion)
def BooleanExpansion.meet (s t : S) := A.neg (P.join (A.neg s) (A.neg t))

theorem BooleanExpansion.mem_meet (s t : S) (x : U) :
    P.mem x (A.meet s t) ↔ P.mem x s ∧ P.mem x t := by
  classical
  simp [meet, A.mem_neg, P.mem_join, not_or]

/-- Boundedly supported subsets of the naturals. -/
def Stops (X : Nat → Prop) := ∃ n, ∀ x, n ≤ x → ¬ X x
/-- Exactly the finite and cofinite subsets, via an eventually constant tail. -/
def Settles (X : Nat → Prop) := ∃ n, ∀ x, n ≤ x → (X x ↔ X n)

private def modelOf (K : (Nat → Prop) → Prop)
    (e : K (fun _ => False)) (s : ∀ x, K (· = x))
    (j : ∀ X Y, K X → K Y → K (fun x => X x ∨ Y x)) : Population Nat (Subtype K) where
  mem x t := t.val x
  zero := ⟨_, e⟩
  sing x := ⟨_, s x⟩
  join a b := ⟨_, j _ _ a.property b.property⟩
  ext h := Subtype.ext (funext fun _ => propext (h _))
  mem_zero _ := id
  mem_sing _ _ := Iff.rfl
  mem_join _ _ _ := Iff.rfl

def finiteStates : Population Nat (Subtype Stops) :=
  modelOf Stops ⟨0, fun _ _ => id⟩
    (fun n => ⟨n+1, fun x h e => by omega⟩)
    (by
      rintro x y ⟨m,h⟩ ⟨n,k⟩
      exact ⟨max m n, fun z p => fun e => e.elim (h z (by omega)) (k z (by omega))⟩)

theorem stops_settles {X} (h : Stops X) : Settles X := by
  obtain ⟨n,p⟩ := h
  exact ⟨n, fun z e => iff_of_false (p z e) (p n (Nat.le_refl _))⟩

def finCofinStates : Population Nat (Subtype Settles) :=
  modelOf Settles (stops_settles ⟨0, fun _ _ => id⟩)
    (fun n => stops_settles ⟨n+1, fun x h e => by omega⟩)
    (by
      rintro x y ⟨m,h⟩ ⟨n,k⟩
      refine ⟨max m n, fun z p => or_congr ?_ ?_⟩
      · exact (h z (by omega)).trans (h _ (by omega)).symm
      · exact (k z (by omega)).trans (k _ (by omega)).symm)

def finCofinBoolean : finCofinStates.BooleanExpansion where
  top := ⟨fun _ => True, 0, fun _ _ => Iff.rfl⟩
  neg s := ⟨fun x => ¬ s.val x, by
    obtain ⟨m,h⟩ := s.property
    exact ⟨m, fun z e => not_congr (h z e)⟩⟩
  mem_top _ := trivial
  mem_neg _ _ := Iff.rfl

theorem no_infinite_top : ¬ ∃ s, ∀ x, finiteStates.mem x s := by
  rintro ⟨s, h⟩
  obtain ⟨n,p⟩ := s.property
  exact p n (Nat.le_refl _) (h n)

theorem no_even_state : ¬ ∃ s, ∀ x, finCofinStates.mem x s ↔ x % 2 = 0 := by
  rintro ⟨s,h⟩
  obtain ⟨n,p⟩ := s.property
  have k := (p (2*n) (by omega)).trans (p (2*n+1) (by omega)).symm
  have e := (h (2*n+1)).1 (k.1 ((h (2*n)).2 (by omega)))
  omega
end Population

namespace Selector
variable {A : Type u}

noncomputable def states : Population A (Selector A) where
  mem a s := decode s a
  zero := encode (fun _ => False)
  sing a := encode (· = a)
  join s t := encode (fun a => decode s a ∨ decode t a)
  ext := by
    intro s t h
    have e : decode s = decode t := funext fun a => propext (h a)
    simpa using congrArg encode e
  mem_zero := by simp
  mem_sing := by simp
  mem_join := by simp

noncomputable def boolean : (states (A:=A)).BooleanExpansion where
  top := encode (fun _ => True)
  neg s := encode (fun a => ¬decode s a)
  mem_top := by simp [states]
  mem_neg := by simp [states]

theorem meet_comp (s t : Selector A) : (boolean.meet s t).run = s.run ∘ t.run := by
  have e : boolean.meet s t = encode (fun a => decode s a ∧ decode t a) := by
    apply states.ext
    intro a
    rw [boolean.mem_meet]
    change _ ↔ decode _ a
    rw [decode_encode]
    rfl
  rw [e, ←compose_encode, encode_decode, encode_decode]

theorem pointed_not_selector :
    ∃ f : Option Bool → Option Bool, f none = none ∧ ¬ ∃ s : Selector Bool, s.run = f := by
  refine ⟨Option.map (!·), rfl, ?_⟩
  rintro ⟨s,h⟩
  have k := s.choices true
  simp [h] at k

theorem no_singleton_encoding (f : (Unit → Prop) → Unit → Unit) :
    ¬ (∀ ⦃s t⦄, f s = f t → s = t) := by
  intro inj
  have k : (fun _ : Unit => True) = (fun _ => False) :=
    inj (funext fun _ => Subsingleton.elim _ _)
  exact Eq.mp (congrFun k ()) trivial
end Selector
end MST

namespace MST.Events

def one (t : Bool) : Dated Unit Unit Bool where
  dom := fun _ => True
  out _ _ := ()
  atTime _ _ := t
  faithful _ _ _ _ _ := rfl

def empty : Dated Unit Unit Bool where
  dom := fun _ => False
  out _ p := p.elim
  atTime _ p := p.elim
  faithful _ _ _ _ _ := rfl

theorem ordinary_empty (a c : Unit) (t v : Bool) :
    ¬ ∃ b u, (one false).event.graph a t b u ∧ (one true).event.graph b u c v := by
  simp [one, Dated.event]
  grind

def wait (b : Unit) (u : Bool) (b' : Unit) (u' : Bool) := b = b' ∧ u = false ∧ u' = true

theorem wait_splices : ∃ b u b' u', (one false).event.graph () false b u ∧
    wait b u b' u' ∧ (one true).event.graph b' u' () true :=
  ⟨(),false,(),true,⟨trivial,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨trivial,rfl,rfl,rfl⟩⟩

theorem total_restrictions : ∃ E F : Event Unit Unit Bool, E ≠ F ∧
    (∀ a t b u, E.graph a t b u → (a,t) = (b,u)) ∧
    (∀ a t b u, F.graph a t b u → (a,t) = (b,u)) := by
  refine ⟨(one false).event, empty.event, ?_, ?_, ?_⟩
  · intro eq
    have h : (one false).event.graph () false () false := ⟨trivial,rfl,rfl,rfl⟩
    rw [eq] at h
    exact h.choose
  · intro a t b u h; rw [(one false).event.instant h]
  · intro a t b u h; exact False.elim h.choose

theorem identity_not_event {A I : Type u} (a : A) {i j : I} (ne : i ≠ j) :
    ¬ ∃ E : Event A A I, ∀ x t, E.graph x t x t := by
  rintro ⟨E,h⟩; exact ne (E.once (h a i) (h a j))
end MST.Events

namespace MST.Future
variable {Obj : Type u} {C : Cat Obj} (F : Act C)
variable {Lab : Obj → Type l} {Val : {a : Obj} → Lab a → Type z}
variable (o : (a : Obj) → (j : Lab a) → F.carrier a → Val j)

def actual : Act C where
  carrier := image F o
  map f y := ⟨(Beh (Lab:=Lab) (Val:=Val)).map f y.val, by
    obtain ⟨x,h⟩ := y.property
    exact ⟨F.map f x, by rw [(behMap F o).natural,h]⟩⟩
  map_id a x := Subtype.ext ((Beh (Lab:=Lab) (Val:=Val)).map_id a x.val)
  map_comp f g x := Subtype.ext ((Beh (Lab:=Lab) (Val:=Val)).map_comp f g x.val)

noncomputable def toImage : NatMap (quotient F o) (actual F o) where
  app a := (imageIso F o a).toFun
  natural := by
    intro a b f t
    obtain ⟨x,rfl⟩ := project_onto F o a t
    exact Subtype.ext ((behMap F o).natural f x)

theorem factorization (a) (x : F.carrier a) :
    ((toImage F o).app a ((project F o).app a x)).val = (behMap F o).app a x := rfl

noncomputable def fromImage : NatMap (actual F o) (quotient F o) where
  app a := (imageIso F o a).invFun
  natural := by
    intro a b f t
    rw [← (imageIso F o a).rightInv t]
    change (imageIso F o b).invFun ((actual F o).map f ((toImage F o).app a ((imageIso F o a).invFun t))) = _
    rw [←(toImage F o).natural]
    exact ((imageIso F o b).leftInv _).trans
      (congrArg ((quotient F o).map f) ((imageIso F o a).leftInv ((imageIso F o a).invFun t)).symm)

theorem image_inverse (a) :
    (∀ x, (fromImage F o).app a ((toImage F o).app a x) = x) ∧
    (∀ y, (toImage F o).app a ((fromImage F o).app a y) = y) :=
  ⟨(imageIso F o a).leftInv, (imageIso F o a).rightInv⟩

theorem read_unique (a) (j : Lab a) (g : (quotient F o).carrier a → Val j)
    (h : ∀ x, g ((project F o).app a x) = o a j x) : g = read F o a j := by
  funext t
  obtain ⟨x, rfl⟩ := project_onto F o a t
  exact h x
end MST.Future
