import MST.Kan
namespace MST
abbrev preCat {O : Type u} (C : Cat.{u,v} O) : Cat (Pre.{u,v,w} C) where
  Hom := Trans
  id := Trans.id
  comp := Trans.thenMap
  id_comp _ := Trans.ext rfl
  comp_id _ := Trans.ext rfl
  assoc _ _ _ := Trans.ext rfl
namespace Extension
variable {O : Type u} {C : Cat.{u,v} O} (Q : Act C)
def extend : Act (preCat.{u,v,v} C) where
  carrier := Coend.L Q
  map := fun {_ _} f => Coend.map Q _ f
  map_id _ _ := congrFun (Coend.map_id Q _) _
  map_comp f g x := congrFun (Coend.map_comp Q _ f g) x
variable (H : Act (preCat.{u,v,v} C))
abbrev restricted : Act C where
  carrier a := H.carrier (Yoneda.y C a)
  map f := H.map (Yoneda.arrow C f)
  map_id a x := by
    have h : Yoneda.arrow C (C.id a) = Trans.id (Yoneda.y C a) := by
      apply Trans.ext; funext b g; exact C.comp_id g
    rw [h]; exact H.map_id _ x
  map_comp f g x := by
    have h : Yoneda.arrow C (C.comp f g) = (preCat C).comp (Yoneda.arrow C f) (Yoneda.arrow C g) := by
      apply Trans.ext; funext a k; exact (C.assoc k f g).symm
    rw [h]; exact H.map_comp _ _ _
def unit : NatMap Q (restricted (extend Q)) where
  app a z := Coend.elt Q _ a (C.id a) z
  natural {a b} f z := by
    change Coend.elt Q (Yoneda.y C b) b (C.id b) (Q.map f z) = Coend.elt Q (Yoneda.y C b) a (C.comp (C.id a) f) z
    exact (Coend.slide Q (Yoneda.y C b) f (C.id b) z).symm.trans
      (congrArg (fun k => Coend.elt Q (Yoneda.y C b) a k z) ((C.comp_id f).trans (C.id_comp f).symm))
variable (η : NatMap Q (restricted H))
def descend (P : Pre C) : Coend.L Q P → H.carrier P :=
  Quot.lift (fun x => H.map (Yoneda.point C P x.2.1) (η.app x.1 x.2.2)) (by
    intro x y e
    cases e with
    | edge f p z =>
      change H.map (Yoneda.point C P (P.pull f p)) (η.app _ z) =
        H.map (Yoneda.point C P p) (η.app _ (Q.map f z))
      rw [Yoneda.point_natural]
      exact (H.map_comp (Yoneda.arrow C f) (Yoneda.point C P p) _).trans
        (congrArg (H.map (Yoneda.point C P p)) (η.natural f z).symm))
def canonical : NatMap (extend Q) H where
  app P := descend Q H η P
  natural {P R} f x := by
    induction x using Quot.inductionOn with
    | _ x =>
      rcases x with ⟨a,p,z⟩
      change H.map (Yoneda.point C R (f.app a p)) _ = H.map f (H.map (Yoneda.point C P p) _)
      rw [← H.map_comp]
      apply congrArg (fun k => H.map k (η.app a z))
      apply Trans.ext; funext b g; exact (f.nat g p).symm
theorem restricts (a z) : (canonical Q H η).app _ ((unit Q).app a z) = η.app a z := by
  change H.map (Yoneda.point C (Yoneda.y C a) (C.id a)) (η.app a z) = _
  have e : Yoneda.point C (Yoneda.y C a) (C.id a) = (preCat C).id _ := by
    apply Trans.ext; funext b f; exact C.comp_id f
  rw [e,H.map_id]
theorem unique (θ : NatMap (extend Q) H)
    (h : ∀ a z, θ.app _ ((unit Q).app a z) = η.app a z) : θ = canonical Q H η := by
  apply NatMap.ext; funext P x
  induction x using Quot.inductionOn with
  | _ x =>
    rcases x with ⟨a,p,z⟩
    have nat := θ.natural (Yoneda.point C P p) ((unit Q).app a z)
    change θ.app P (Coend.elt Q P a (P.pull (C.id a) p) z) = _ at nat
    rw [P.pull_id] at nat
    exact nat.trans (congrArg _ (h a z))
end Extension
end MST
