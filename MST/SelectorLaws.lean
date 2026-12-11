import MST.Selector
import MST.Observation
namespace MST.Selector
variable {A : Type u} {B : Type v} {D : Type w}
theorem evaluation {I : Type w} (a : I → A → Prop) (i : I) :
    (fun t : Option A × I => (encode (a t.2)).run t.1) ∘ (fun x => (x,i)) = (encode (a i)).run := rfl
theorem readout_unique (a : (A → Prop) → D) :
    ∃ g : Selector A → D, (∀ s, g (encode s) = a s) ∧
      ∀ h : Selector A → D, (∀ s, h (encode s) = a s) → h = g := by
  refine ⟨a ∘ decode,fun s => congrArg a (decode_encode s),?_⟩
  intro h hh; funext t; exact (congrArg h (encode_decode t)).symm.trans (hh _)
theorem image_empty (f : A → B) : forwardImage f (fun _ => False) = fun _ => False := by
  funext b; apply propext; exact ⟨fun ⟨_,h,_⟩ => h,False.elim⟩
theorem image_union (f : A → B) (s t : A → Prop) :
    forwardImage f (fun a => s a ∨ t a) = fun b => forwardImage f s b ∨ forwardImage f t b := by
  funext b; apply propext; constructor
  · rintro ⟨a,h,e⟩; exact h.elim (fun h => Or.inl ⟨a,h,e⟩) (fun h => Or.inr ⟨a,h,e⟩)
  · rintro (⟨a,h,e⟩|⟨a,h,e⟩); exact ⟨a,Or.inl h,e⟩; exact ⟨a,Or.inr h,e⟩
theorem image_inter_iff (f : A → B) :
    (∀ s t : A → Prop, forwardImage f (fun a => s a ∧ t a) =
      fun b => forwardImage f s b ∧ forwardImage f t b) ↔ (∀ ⦃a b⦄, f a = f b → a = b) := by
  constructor
  · intro h a b e
    obtain ⟨z,⟨za,zb⟩,_⟩ := Eq.mpr (congrFun (h (· = a) (· = b)) (f a))
      ⟨⟨a,rfl,rfl⟩,⟨b,rfl,e.symm⟩⟩
    exact za.symm.trans zb
  · intro inj s t; funext b; apply propext; constructor
    · rintro ⟨a,⟨hs,ht⟩,e⟩; exact ⟨⟨a,hs,e⟩,⟨a,ht,e⟩⟩
    · rintro ⟨⟨a,hs,ha⟩,⟨b',ht,hb⟩⟩
      exact ⟨a,⟨hs,(inj (ha.trans hb.symm)) ▸ ht⟩,ha⟩
theorem image_top_iff (f : A → B) :
    forwardImage f (fun _ => True) = (fun _ => True) ↔ ∀ b, ∃ a, f a = b := by
  constructor
  · intro h b; obtain ⟨a,_,e⟩ := Eq.mpr (congrFun h b) trivial; exact ⟨a,e⟩
  · intro h; funext b; apply propext; obtain ⟨a,e⟩ := h b
    exact ⟨fun _ => trivial,fun _ => ⟨a,trivial,e⟩⟩
theorem image_adjunction (f : A → B) (s : A → Prop) (t : B → Prop) :
    (∀ b, forwardImage f s b → t b) ↔ (∀ a, s a → t (f a)) :=
  ⟨fun h a hs => h _ ⟨a,hs,rfl⟩,fun h _ ⟨a,hs,e⟩ => e ▸ h a hs⟩
theorem conjugacy (f : Iso A B) (s : A → Prop) :
    (push f.toFun (encode s)).run = Option.map f.toFun ∘ (encode s).run ∘ Option.map f.invFun := by
  classical
  have sq : Square f.toFun s (forwardImage f.toFun s) := by
    apply (S3 _ _ _).2; funext a; apply propext
    refine ⟨fun h => ⟨a,h,rfl⟩,fun ⟨b,h,e⟩ => ?_⟩
    exact (show b=a from (f.leftInv b).symm.trans ((congrArg f.invFun e).trans (f.leftInv a))) ▸ h
  rw [push_encode]
  funext z; cases z with
  | none => rfl
  | some b =>
    have e := congrFun sq (some (f.invFun b))
    simpa [Function.comp_def,f.rightInv] using e.symm

def partialImage (f : A → Option B) (s : A → Prop) : B → Prop := fun b => ∃ a, s a ∧ f a = some b
theorem partial_comp (f : A → Option B) (g : B → Option D) (s : A → Prop) :
    partialImage (fun a => (f a).bind g) s = partialImage g (partialImage f s) := by
  funext d; apply propext; constructor
  · rintro ⟨a,hs,e⟩
    cases h : f a with
    | none => simp [h] at e
    | some b => exact ⟨b,⟨a,hs,h⟩,by simpa [h] using e⟩
  · rintro ⟨b,⟨a,hs,h⟩,e⟩; exact ⟨a,hs,by simp [h,e]⟩
end MST.Selector

namespace MST.Observation
variable {X : Type u} {Y : Type v} {Z : Type w}
theorem unique_iff_onto (c : X → Y) (a : X → Z) (d₀ d₁ : Z) (ne : d₀ ≠ d₁)
    (hc : ConstantOnFibres c a) :
    (∀ g h : Y → Z, a = g ∘ c → a = h ∘ c → g = h) ↔ ∀ y, image c y := by
  classical
  constructor
  · intro hu y
    apply Classical.byContradiction; intro hy
    have e := hu (descend c a d₀) (descend c a d₁)
      (funext fun x => (descend_at c a d₀ hc x).symm) (funext fun x => (descend_at c a d₁ hc x).symm)
    exact ne (by simpa [descend,hy] using congrFun e y)
  · intro onto g h hg hh; exact funext fun y => unique_on_image c a hg hh y (onto y)
end MST.Observation
