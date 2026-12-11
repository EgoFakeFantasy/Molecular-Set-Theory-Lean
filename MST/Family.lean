import MST.Population
namespace MST.Family
def fiber {A B : Type u} (p : A → B) (b : B) := {a : A // p a = b}
def S5 (p : A → B) : Iso ((b : B) × fiber p b) A where
  toFun x := x.2.val
  invFun a := ⟨p a,a,rfl⟩
  leftInv := by rintro ⟨b,a,rfl⟩; rfl
  rightInv _ := rfl
def recover {J : Type u} (A : J → Type u) (j : J) : Iso (fiber (fun x : Sigma A => x.1) j) (A j) where
  toFun x := x.property ▸ x.val.2
  invFun a := ⟨⟨j,a⟩,rfl⟩
  leftInv := by rintro ⟨⟨j',a⟩,rfl⟩; rfl
  rightInv _ := rfl
def over {J K : Type u} (A : J → Type u) (B : K → Type u) (f : J → K) :
    Iso ((j : J) → A j → B (f j))
      {h : Sigma A → Sigma B // ∀ x, (h x).1 = f x.1} where
  toFun g := ⟨fun x => ⟨f x.1,g x.1 x.2⟩, fun _ => rfl⟩
  invFun h j a := (h.property ⟨j,a⟩) ▸ (h.val ⟨j,a⟩).2
  leftInv _ := rfl
  rightInv h := by
    apply Subtype.ext; funext x
    have eta (z : Sigma B) (i : K) (e : z.1 = i) : Sigma.mk i (e ▸ z.2) = z := by
      cases z; cases e; rfl
    exact eta (h.val x) _ (h.property x)
end MST.Family
