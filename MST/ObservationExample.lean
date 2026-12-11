import MST.Future
import MST.Observation

/-! A readout natural into a constant functor cannot change along an
action. The behaviour functor has no such restriction. -/
namespace MST.Future
universe u v w x
variable {O : Type u} {C : Cat.{u,v} O}

def constant (C : Cat.{u,v} O) (K : Type w) : Act C where
  carrier _ := K
  map _ k := k
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

theorem constant_criterion (F : Act C) {K : Type w} (o : ∀ a, F.carrier a → K) :
    (∃ f : NatMap F (constant C K), f.app = o) ↔
      ∀ {a b} (g : C.Hom a b) x, o b (F.map g x) = o a x := by
  constructor
  · rintro ⟨f,rfl⟩ _ _ g x; exact f.natural g x
  · intro h; exact ⟨⟨o,h⟩,rfl⟩

namespace Three
/-- The two arrows are the identity and the idempotent action. -/
abbrev C₃ : Cat Unit where
  Hom _ _ := Bool
  id _ := false
  comp f g := f || g
  id_comp _ := rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> rfl

def step (i : Fin 3) : Fin 3 := if i=0 then 0 else 2

abbrev F : Act C₃ where
  carrier _ := Fin 3
  map f i := if f then step i else i
  map_id _ _ := rfl
  map_comp f g i := by
    have idem : ∀ j, step (step j) = step j := by decide
    cases f <;> cases g <;> simp [idem]

def readout (i : Fin 3) : Nat := if i=2 then 1 else 0

theorem factors_now :
    (∃ f : Nat → Nat, readout = f ∘ readout) ∧ readout 0 = readout 1 :=
  ⟨⟨id,rfl⟩,rfl⟩

theorem no_step : ¬ ∃ f : Nat → Nat, ∀ i, f (readout i) = readout (step i) := by
  rintro ⟨f,h⟩
  exact Nat.zero_ne_one ((h 0).symm.trans (h 1))

theorem no_constant :
    ¬ ∃ f : NatMap F (constant C₃ Nat), f.app = fun _ => readout := by
  rintro ⟨f,h⟩
  have e : f.app () (step 1) = f.app () 1 := f.natural (a:=()) (b:=()) true 1
  rw [h] at e
  exact Nat.zero_ne_one e.symm

theorem all_distinguished (i j : Fin 3) :
    Agree F (Lab:=fun _ => Unit) (Val:=fun _ => Nat) (fun _ _ => readout) () i j ↔ i=j := by
  constructor
  · intro h
    have k : ∀ i j, readout i = readout j → readout (step i) = readout (step j) → i=j :=
      by decide
    exact k i j (h () false ()) (h () true ())
  · rintro rfl _ _ _; rfl
end Three
end MST.Future
