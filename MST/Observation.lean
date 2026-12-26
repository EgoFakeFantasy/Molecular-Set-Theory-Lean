import MST.Population
namespace MST
namespace Observation
variable {X : Type u} {Y : Type v} {Z : Type w}
def ConstantOnFibres (c : X → Y) (a : X → Z) : Prop :=
  ∀ x x', c x = c x' → a x = a x'
def image (c : X → Y) (y : Y) := ∃ x, c x = y
/-- Canonically determined on the image, with specified default on its complement. -/
noncomputable def descend (c : X → Y) (a : X → Z) (default : Z) (y : Y) : Z := by
  classical
  exact if h : image c y then a h.choose else default
theorem descend_at (c : X → Y) (a : X → Z) (d : Z) (h : ConstantOnFibres c a) (x : X) :
    descend c a d (c x) = a x := by
  classical
  have hi : image c (c x) := ⟨x,rfl⟩
  simp only [descend, dite_eq_left hi]
  exact h _ _ hi.choose_spec
theorem O1 (c : X → Y) (a : X → Z) (d : Z) :
    (∃ γ : Y → Z, a = γ ∘ c) ↔ ConstantOnFibres c a := by
  constructor
  · rintro ⟨γ,rfl⟩ x x' e; exact congrArg γ e
  · intro h; exact ⟨descend c a d, funext (fun x => (descend_at c a d h x).symm)⟩
theorem all_solutions (c : X → Y) (a : X → Z) (d : Z) (h : ConstantOnFibres c a) (γ : Y → Z) :
    a = γ ∘ c ↔ ∀ y, image c y → γ y = descend c a d y := by
  constructor
  · rintro e _ ⟨x,rfl⟩
    exact (congrFun e x).symm.trans (descend_at c a d h x).symm
  · intro e; funext x
    exact (descend_at c a d h x).symm.trans (e (c x) ⟨x,rfl⟩).symm
theorem unique_on_image (c : X → Y) (a : X → Z) {γ η : Y → Z}
    (h : a = γ ∘ c) (h' : a = η ∘ c) :
    ∀ y, image c y → γ y = η y := by
  rintro _ ⟨x,rfl⟩; exact (congrFun h x).symm.trans (congrFun h' x)
end Observation
end MST
