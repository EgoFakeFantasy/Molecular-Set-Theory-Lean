import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.LinearAlgebra.Quotient.Basic
import MSTMath.GradedRelations

namespace MST.Chains
open Finset
abbrev F2 := ZMod 2
abbrev Space (X : Type*) := Finset X →₀ F2
variable {X Y Z : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
noncomputable def basisVector (s : Finset X) : Space X := Finsupp.single s 1
noncomputable def faces (s : Finset X) : Space X :=
  if 1 < s.card then ∑ i ∈ s, basisVector (s.erase i) else 0
noncomputable def boundary : Space X →ₗ[F2] Space X := Finsupp.linearCombination _ faces
@[simp] theorem boundary_single (s : Finset X) : boundary (basisVector s) = faces s := by
  simp [boundary,basisVector]
omit [DecidableEq X] in
theorem cancel (v : Space X) : v + v = 0 := by
  ext s; simp only [Finsupp.add_apply,Finsupp.zero_apply]; exact ZModModule.add_self _

private theorem swapErase (s : Finset X) (i j : X) :
    (s.erase i).erase j = (s.erase j).erase i := by ext; simp [and_left_comm]

theorem boundary_faces (s : Finset X) : boundary (faces s) = 0 := by
  classical
  by_cases h : 1 < s.card
  · rw [faces,ite_eq_left h,map_sum]
    simp only [boundary_single]
    by_cases big : 2 < s.card
    · let D := (s ×ˢ s).filter (fun p : X × X => p.1 ≠ p.2)
      let v := fun p : X × X => basisVector ((s.erase p.1).erase p.2)
      have dom : ∀ p : X × X, p ∈ D ↔ p.1 ∈ s ∧ p.2 ∈ s.erase p.1 := by
        intro p; simp [D,and_left_comm,and_comm,ne_comm]
      have regroup := Finset.sum_finset_product D s (fun i => s.erase i) dom (f:=v)
      have hs : ∑ p ∈ D, v p = 0 := by
        have gs : ∀ p ∈ D, p.swap ∈ D := by
          intro p hp; simpa [D,and_comm,ne_comm] using hp
        refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ gs (fun _ _ => rfl)
        · intro p _; change v p + basisVector ((s.erase p.2).erase p.1) = 0
          rw [swapErase s p.2 p.1]; exact cancel _
        · intro p hp _ eq
          exact (Finset.mem_filter.mp hp).2 (congrArg Prod.snd eq)
      rw [regroup] at hs
      apply Eq.trans _ hs
      apply Finset.sum_congr rfl
      intro i hi
      have hc : 1 < (s.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
      simp [faces,hc,v]
    · apply Finset.sum_eq_zero
      intro i hi
      have hc : ¬1 < (s.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
      simp [faces,hc]
  · simp [faces,h]

/-- Zero on all finite F2-chains, with zero boundary on vertices, not the augmented complex. -/
theorem L6 (c : Space X) : boundary (boundary c) = 0 := by
  have h : (boundary : Space X →ₗ[F2] Space X).comp boundary = 0 := by
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext
    intro z
    change boundary (boundary (Finsupp.single s z)) = 0
    have e : Finsupp.single s z = z • basisVector s := by simp [basisVector,Finsupp.smul_single]
    rw [e,map_smul,map_smul,boundary_single,boundary_faces,smul_zero]
  exact congrArg (fun d : Space X →ₗ[F2] Space X => d c) h

noncomputable def vertexImage (f : X → Y) (s : Finset X) : Space Y := by
  classical
  exact if (s.image f).card = s.card then basisVector (s.image f) else 0
noncomputable def push (f : X → Y) : Space X →ₗ[F2] Space Y := Finsupp.linearCombination _ (vertexImage f)
omit [DecidableEq X] in
@[simp] theorem push_single (f : X → Y) (s : Finset X) :
    push f (basisVector s) = vertexImage f s := by simp [push,basisVector]

private theorem image_erase_good (f : X → Y) (s : Finset X) (i : X) (hi : i ∈ s)
    (hf : Set.InjOn f (s : Set X)) :
    (s.erase i).image f = (s.image f).erase (f i) := by
  ext y
  constructor
  · intro h; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨fun e => ne (hf hm hi e),Finset.mem_image_of_mem f hm⟩
  · intro h; obtain ⟨ne,hm⟩ := Finset.mem_erase.mp h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨fun e => ne (congrArg f e),hx⟩,rfl⟩

private theorem redundant (f : X → Y) (s : Finset X) {i j : X} (hj : j ∈ s)
    (hne : i ≠ j) (he : f i = f j) : (s.erase i).image f = s.image f := by
  ext z; constructor
  · intro h; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hx)
  · intro h; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    by_cases eq : x=i
    · subst x; exact Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨hne.symm,hj⟩,he.symm⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨eq,hx⟩)

theorem natural_basis (f : X → Y) (s : Finset X) :
    boundary (vertexImage f s) = push f (faces s) := by
  classical
  by_cases inj : Set.InjOn f (s : Set X)
  · have card := Finset.card_image_of_injOn inj
    rw [vertexImage,ite_eq_left card,boundary_single]
    by_cases large : 1 < s.card
    · simp only [faces,card,ite_eq_left large,map_sum,push_single]
      rw [Finset.sum_image (by simpa using inj)]
      apply Finset.sum_congr rfl
      intro i hi
      have child : Set.InjOn f (s.erase i : Finset X) :=
        inj.mono (fun _ hx => Finset.mem_of_mem_erase hx)
      rw [vertexImage,ite_eq_left (Finset.card_image_of_injOn child),image_erase_good f s i hi inj]
    · simp [faces,card,large]
  · have hc := Finset.card_image_iff.not.mpr inj
    rw [vertexImage,ite_eq_right hc,map_zero]
    by_cases large : 1 < s.card
    · rw [faces,ite_eq_left large,map_sum]
      simp only [push_single]
      obtain ⟨i,hi,j,hj,he,ne⟩ : ∃ i ∈ s, ∃ j ∈ s, f i = f j ∧ i ≠ j := by
        by_contra! none
        exact inj (fun _ hx _ hy h => none _ hx _ hy h)
      have same : vertexImage f (s.erase i) = vertexImage f (s.erase j) := by
        simp only [vertexImage,redundant f s hj ne he,redundant f s hi ne.symm he.symm,
          Finset.card_erase_of_mem hi,Finset.card_erase_of_mem hj]
      have hj' := Finset.mem_erase.mpr ⟨ne.symm,hj⟩
      have zeroRest : ∑ k ∈ (s.erase i).erase j, vertexImage f (s.erase k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        obtain ⟨kj,km⟩ := Finset.mem_erase.mp hk
        have ki := (Finset.mem_erase.mp km).1
        have bad : ¬Set.InjOn f (s.erase k : Finset X) :=
          fun hk => ne (hk (Finset.mem_erase.mpr ⟨ki.symm,hi⟩) (Finset.mem_erase.mpr ⟨kj.symm,hj⟩) he)
        simp [vertexImage,Finset.card_image_iff.not.mpr bad]
      rw [← Finset.add_sum_erase s _ hi,← Finset.add_sum_erase (s.erase i) _ hj',zeroRest,add_zero,same,cancel]
    · simp [faces,large]

theorem L7 (f : X → Y) (c : Space X) :
    boundary (push f c) = push f (boundary c) := by
  have h : boundary.comp (push f) = (push f).comp boundary := by
    apply Finsupp.lhom_ext'; intro s
    apply LinearMap.ext; intro z
    change boundary (push f (Finsupp.single s z)) = push f (boundary (Finsupp.single s z))
    have e : Finsupp.single s z = z • basisVector s := by simp [basisVector,Finsupp.smul_single]
    rw [e,map_smul,map_smul,map_smul,map_smul,push_single,boundary_single,natural_basis]
  exact congrArg (fun d : Space X →ₗ[F2] Space Y => d c) h
end MST.Chains
