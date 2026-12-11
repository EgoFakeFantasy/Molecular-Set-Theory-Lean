import MST.Future

/-! Dynamics, the ordinary pointed-set adjunction and its distinction
from a natural surjection on arrows. -/

namespace MST.Dynamics
variable {O : Type u} {C : Cat O} {F G : Act C}
variable (η : NatMap F G)
variable (φ : ∀ j, Iso (F.carrier j) (G.carrier j))
variable (agrees : ∀ j, η.app j = (φ j).toFun)

def inverse (eqn : ∀ j, η.app j = (φ j).toFun) : NatMap G F where
  app j := (φ j).invFun
  natural := by
    intro a b f y
    have h := η.natural f ((φ a).invFun y)
    rw [eqn,eqn,(φ a).rightInv] at h
    exact (congrArg (φ b).invFun h.symm).trans ((φ b).leftInv _)

include agrees in
theorem conjugacy (a : O) :
    (inverse η φ agrees).app a ∘ η.app a = id ∧
    η.app a ∘ (inverse η φ agrees).app a = id := by
  rw [agrees]
  exact ⟨funext (φ a).leftInv, funext (φ a).rightInv⟩

abbrev clock : Cat Unit where
  Hom _ _ := Nat
  id _ := 0
  comp m n := m + n
  id_comp := Nat.zero_add
  comp_id := Nat.add_zero
  assoc := Nat.add_assoc

abbrev cycle (n : Nat) (hn : 0 < n) : Act clock where
  carrier _ := Fin n
  map k x := ⟨(x.val + k) % n, Nat.mod_lt _ hn⟩
  map_id a x := Fin.ext (by
    change (x.val + 0) % n = x.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt])
  map_comp k l x := Fin.ext (by
    change (x.val + (k+l)) % n = ((x.val+k) % n + l) % n
    rw [Nat.mod_add_mod, Nat.add_assoc])

def fold : NatMap (cycle 4 (by decide)) (cycle 2 (by decide)) where
  app _ x := ⟨x.val % 2, by omega⟩
  natural k x := Fin.ext (by
    change ((x.val + k) % 4) % 2 = (x.val % 2 + k) % 2
    rw [Nat.mod_add_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)])

theorem fold_onto (a) (y : (cycle 2 (by decide)).carrier a) : ∃ x, fold.app a x = y :=
  ⟨(⟨y.val,by have h : y.val < 2 := y.isLt; omega⟩ : Fin 4), Fin.ext (Nat.mod_eq_of_lt y.isLt)⟩

theorem fold_not_invertible :
    ¬ ∃ g : Fin 2 → Fin 4, ∀ x : Fin 4, g (fold.app () x) = x := by
  rintro ⟨g,h⟩
  have e : (0 : Fin 4) = 2 := (h 0).symm.trans (h 2)
  exact (by decide : (0 : Fin 4) ≠ 2) e

structure Pointed (Y : Type v) where
  star : Y

abbrev Preserves (X : Type u) {Y : Type v} (p : Pointed Y) :=
  {f : Option X → Y // f none = p.star}
variable {X : Type u} {Y : Type v} {X' : Type w} {Y' : Type z}

def pointedAdj (X : Type u) (p : Pointed Y) : Iso (Preserves X p) (X → Y) where
  toFun f := f.val ∘ some
  invFun g := ⟨fun | none => p.star | some x => g x,rfl⟩
  leftInv f := Subtype.ext (by funext x; cases x; exact f.property.symm; rfl)
  rightInv _ := rfl

def sandwich {p : Pointed Y} {q : Pointed Y'} (i : X' → X)
    (u : Y → Y') (h : u p.star = q.star) (f : Preserves X p) : Preserves X' q :=
  ⟨u ∘ f.val ∘ Option.map i, by simp [f.property, h]⟩

theorem adj_natural {p : Pointed Y} {q : Pointed Y'} (i : X' → X)
    (u : Y → Y') (h : u p.star = q.star) (f : Preserves X p) :
    (pointedAdj X' q).toFun (sandwich i u h f) = u ∘ (pointedAdj X p).toFun f ∘ i := rfl

theorem unit_not_onto (X : Type u) : ¬ ∀ y : Option X, ∃ x, some x = y := by
  intro h
  obtain ⟨_,e⟩ := h none
  cases e

def weak (f : X → Y × Bool) : X → Y := Prod.fst ∘ f
theorem weak_natural (i : X' → X) (u : Y → Y') (f : X → Y × Bool) :
    weak (Prod.map u id ∘ f ∘ i) = u ∘ weak f ∘ i := rfl

theorem weak_onto (f : X → Y) : ∃ g, weak g = f := ⟨fun x => (f x,false),rfl⟩

theorem weak_not_iso : ¬ Nonempty (Iso (Unit → Unit × Bool) (Unit → Unit)) := by
  rintro ⟨e⟩
  have h : e.toFun (fun _ => ((),false)) = e.toFun (fun _ => ((),true)) :=
    funext fun _ => Subsingleton.elim _ _
  have eq := congrArg e.invFun h
  rw [e.leftInv,e.leftInv] at eq
  have he : ((),false) = ((),true) := congrFun eq ()
  cases he

theorem reverse_not_inverse :
    ∃ (f : Bool → Unit) (g : Unit → Bool), g ∘ f ≠ id := by
  refine ⟨fun _ => (), fun _ => false, ?_⟩
  intro h
  have e : false = true := congrFun h true
  cases e
end MST.Dynamics
