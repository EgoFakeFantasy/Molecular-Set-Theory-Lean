import MST.Colimits
namespace MST.Density
universe u
variable {O : Type u} {C : Cat.{u,u} O}
variable (H : Act.{u+1,u,u} (preCat.{u,u,u} C))
/-- The usual Hom-out universal property after applying H to an arbitrary small colimit. -/
def Preserves : Prop :=
  ∀ {J : Type u} (D : Colimits.Diagram.{u,u,u} C J) {P : Pre C} (c : Colimits.Colimit D P)
    {Z : Type u} (legs : ∀ j, H.carrier (D.src j) → Z),
    (∀ {j k} (f : D.edge j k) x, legs k (H.map (D.arr f) x) = legs j x) →
    ∃ h : H.carrier P → Z, (∀ j x, h (H.map (c.leg j) x) = legs j x) ∧
      ∀ g, (∀ j x, g (H.map (c.leg j) x) = legs j x) → g = h
variable (Q : Act.{u,u,u} C) (η : NatMap Q (Extension.restricted H))
variable (back : NatMap (Extension.restricted H) Q)
variable (l : ∀ a x, back.app a (η.app a x) = x)
variable (r : ∀ a x, η.app a (back.app a x) = x)
include l r in
theorem invertible (pres : Preserves H) (P : Pre C) :
    ∃ inv : H.carrier P → Coend.L Q P,
      (∀ x, inv ((Extension.canonical Q H η).app P x) = x) ∧
      (∀ y, (Extension.canonical Q H η).app P (inv y) = y) := by
  let D := Colimits.elements P
  let c := Colimits.density P
  let legs (j : (a : O) × P.obj a) (x : H.carrier (Yoneda.y C j.1)) :=
    Coend.elt Q P j.1 j.2 (back.app j.1 x)
  have h : ∀ {j k} (e : D.edge j k) x, legs k (H.map (D.arr e) x) = legs j x := by
    rintro ⟨a,p⟩ ⟨b,q⟩ ⟨f,eq⟩ x
    change Coend.elt Q P b q (back.app b (H.map (Yoneda.arrow C f) x)) = Coend.elt Q P a p (back.app a x)
    apply (congrArg (Coend.elt Q P b q) (back.natural f x)).trans
    exact (Coend.slide Q P f q _).symm.trans (congrArg (fun v => Coend.elt Q P a v _) eq)
  obtain ⟨inv,hi,_⟩ := pres D c legs h
  refine ⟨inv,?_,?_⟩
  · intro x; induction x using Quot.inductionOn with
    | _ x =>
      rcases x with ⟨a,p,z⟩
      have e := hi ⟨a,p⟩ (η.app a z)
      exact e.trans (congrArg (Coend.elt Q P a p) (l a z))
  · let legs' (j : (a : O) × P.obj a) := H.map (Yoneda.point C P j.2)
    have coh : ∀ {j k} (f : D.edge j k) x, legs' k (H.map (D.arr f) x) = legs' j x := by
      intro j k f x; exact (H.map_comp (D.arr f) (c.leg k) x).symm.trans
        (congrArg (fun h => H.map h x) (c.commute f))
    obtain ⟨k,_,hu⟩ := pres D c legs' coh
    have eid : id = k := hu id (fun _ _ => rfl)
    have einv : ((Extension.canonical Q H η).app P ∘ inv) = k := hu _ (by
      rintro ⟨a,p⟩ x
      change (Extension.canonical Q H η).app P (inv (H.map (c.leg ⟨a,p⟩) x)) = _
      rw [hi]
      exact congrArg (H.map (Yoneda.point C P p)) (r a x))
    intro y; exact congrFun (einv.trans eid.symm) y
/-- The specified forward comparison is natural and has a pointwise inverse.
The natural inverse is automatic, and is also proved explicitly below. -/
noncomputable def inverse (pres : Preserves H) : NatMap H (Extension.extend Q) where
  app P := (invertible H Q η back l r pres P).choose
  natural {P R} f x := by
    let th := Extension.canonical Q H η
    let iP := (invertible H Q η back l r pres P)
    let iR := (invertible H Q η back l r pres R)
    have hh : th.app R ((Extension.extend Q).map f (iP.choose x)) = H.map f x :=
      (th.natural f _).trans (congrArg (H.map f) (iP.choose_spec.2 x))
    exact (congrArg iR.choose hh).symm.trans (iR.choose_spec.1 _)
theorem inverse_laws (pres : Preserves H) (P : Pre C) :
    (∀ x, (inverse H Q η back l r pres).app P ((Extension.canonical Q H η).app P x) = x) ∧
    (∀ y, (Extension.canonical Q H η).app P ((inverse H Q η back l r pres).app P y) = y) :=
  (invertible H Q η back l r pres P).choose_spec
end MST.Density
