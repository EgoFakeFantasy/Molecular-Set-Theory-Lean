import MST.Extension
namespace MST.Colimits
/-- A diagram indexed by a small directed graph. This suffices for a diagram
of any ordinary small category by using its arrows as the edge set. -/
structure Diagram {O : Type u} (C : Cat.{u,u} O) (J : Type j) where
  edge : J → J → Type e
  src : J → Pre.{u,u,u} C
  arr : ∀ {a b}, edge a b → Trans (src a) (src b)
variable {O : Type u} {C : Cat.{u,u} O} {J : Type j} (D : Diagram C J)
structure Cone (P : Pre.{u,u,u} C) where
  leg : ∀ j, Trans (D.src j) P
  commute : ∀ {j k} (f : D.edge j k), (D.arr f).thenMap (leg k) = leg j
structure Colimit (P : Pre.{u,u,u} C) extends Cone D P where
  universal : ∀ (R : Pre.{u,u,u} C) (c : Cone D R),
    ∃ t : Trans P R, (∀ j, (leg j).thenMap t = c.leg j) ∧
      ∀ t' : Trans P R, (∀ j, (leg j).thenMap t' = c.leg j) → t' = t
variable (Q : Act.{u,u,u} C)
theorem preserves {P : Pre.{u,u,u} C} (c : Colimit D P) {Z : Type u}
    (legs : ∀ j, Coend.L Q (D.src j) → Z)
    (coh : ∀ {j k} (f : D.edge j k) x, legs k (Coend.map Q _ (D.arr f) x) = legs j x) :
    ∃ h : Coend.L Q P → Z,
      (∀ j x, h (Coend.map Q _ (c.leg j) x) = legs j x) ∧
      ∀ g, (∀ j x, g (Coend.map Q _ (c.leg j) x) = legs j x) → g = h := by
  let t : Cone D (Coend.homPre Q Z) :=
    ⟨fun j => Coend.curry Q _ (legs j),fun {j k} e => by
      apply Trans.ext; funext a p z
      exact coh e (Coend.elt Q _ a p z)⟩
  obtain ⟨k,hk,uk⟩ := c.universal _ t
  refine ⟨Coend.uncurry Q P k,?_,?_⟩
  · intro j x; induction x using Quot.inductionOn with
    | _ x =>
      rcases x with ⟨a,p,z⟩
      exact congrFun (congrFun (congrFun (congrArg Trans.app (hk j)) a) p) z
  · intro g hg
    have eq : Coend.curry Q P g = k := uk _ (fun j => by
      apply Trans.ext; funext a p z; exact hg j (Coend.elt Q _ a p z))
    exact ((Coend.adjoint Q P Z).leftInv g).symm.trans (congrArg (Coend.uncurry Q P) eq)
/-- The canonical category-of-elements diagram; the edge equation is
contravariant, so every arrow is typed in the direction of the actual slide. -/
def elements (P : Pre.{u,u,u} C) : Diagram C ((a : O) × P.obj a) where
  edge x y := {f : C.Hom x.1 y.1 // P.pull f y.2 = x.2}
  src x := Yoneda.y C x.1
  arr f := Yoneda.arrow C f.val
def density (P : Pre.{u,u,u} C) : Colimit (elements P) P where
  leg x := Yoneda.point C P x.2
  commute := by
    rintro ⟨a,p⟩ ⟨b,q⟩ ⟨f,eq⟩
    change (Yoneda.arrow C f).thenMap (Yoneda.point C P q) = Yoneda.point C P p
    rw [←Yoneda.point_natural,eq]
  universal := by
    intro R t
    let m (a) (p : P.obj a) := (t.leg ⟨a,p⟩).app a (C.id a)
    have comm (a b) (f : C.Hom a b) (p : P.obj b) :
        (t.leg ⟨b,p⟩).app a f = m a (P.pull f p) := by
      have e := t.commute (j:=⟨a,P.pull f p⟩) (k:=⟨b,p⟩) ⟨f,rfl⟩
      have h := congrFun (congrFun (congrArg Trans.app e) a) (C.id a)
      change (t.leg ⟨b,p⟩).app a (C.comp (C.id a) f) = _ at h
      exact (congrArg ((t.leg ⟨b,p⟩).app a) (C.id_comp f)).symm.trans h
    let v : Trans P R := ⟨m,fun {a b} f p => by
      have h := (t.leg ⟨b,p⟩).nat f (C.id b)
      change (t.leg ⟨b,p⟩).app a (C.comp f (C.id b)) = _ at h
      exact (comm a b f p).symm.trans ((congrArg ((t.leg ⟨b,p⟩).app a) (C.comp_id f)).symm.trans h)⟩
    refine ⟨v,?_,?_⟩
    · rintro ⟨b,p⟩; apply Trans.ext; funext a f; exact (comm a b f p).symm
    · intro k hk; apply Trans.ext; funext a p
      have h := congrFun (congrFun (congrArg Trans.app (hk ⟨a,p⟩)) a) (C.id a)
      change k.app a (P.pull (C.id a) p) = _ at h
      exact (congrArg (k.app a) (P.pull_id a p)).symm.trans h
end MST.Colimits
