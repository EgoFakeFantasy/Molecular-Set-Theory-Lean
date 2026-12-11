import MSTMath.ControlFactor
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.Dual.Lemmas
noncomputable section
namespace MST.Markov
open Matrix Module Submodule
variable {S D : Type*} [Fintype S] [Fintype D] (B : Matrix S D ℝ)

omit [Fintype D] in
theorem hull_affine : affineSpan ℝ (hull B) = affineSpan ℝ (Set.range B.row) := by
  classical
  apply le_antisymm
  · apply affineSpan_le.2
    intro z hz
    obtain ⟨p,_,h,rfl⟩ := (hull_coefficients B z).1 hz
    have := affineCombination_mem_affineSpan (s:=Finset.univ) (w:=p) h B.row
    rw [Finset.affineCombination_eq_linear_combination _ _ _ h] at this
    exact this
  · apply affineSpan_mono
    rintro _ ⟨s,rfl⟩
    apply (hull_coefficients _ _).2
    refine ⟨Pi.single s 1,?_,?_,?_⟩
    · intro a; by_cases h : a=s <;> simp [h]
    · simp [Pi.single_apply]
    · ext j
      simp [Pi.single_apply,ite_apply,eq_comm]

theorem row_onto (ind : LinearIndependent ℝ B.col) : Function.Surjective B.vecMul := by
  classical
  have hk : LinearMap.ker (Matrix.toLin' B)=⊥ := LinearMap.ker_eq_bot.2 (Matrix.mulVec_injective_iff.2 ind)
  obtain ⟨g,he⟩ := (Matrix.toLin' B).exists_leftInverse_of_injective hk
  have m := congrArg LinearMap.toMatrix' he
  simp only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] at m
  intro z; refine ⟨z ᵥ* LinearMap.toMatrix' g,?_⟩
  change (z ᵥ* LinearMap.toMatrix' g) ᵥ* B = z
  rw [vecMul_vecMul,m,vecMul_one]

theorem affine_mem_iff (ind : LinearIndependent ℝ B.col) (i : D) (first : B.col i = 1) (z : D → ℝ) :
    z ∈ affineSpan ℝ (hull B) ↔ z i=1 := by
  classical
  have unit (j : S) : B j i = 1 := congrFun first j
  rw [hull_affine,mem_affineSpan_iff_eq_affineCombination]
  constructor
  · rintro ⟨f,w,hw,rfl⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,Finset.sum_apply]
    simpa [Pi.smul_apply,smul_eq_mul,Matrix.row_def,unit] using hw
  · intro hz; obtain ⟨w,hw⟩ := row_onto B ind z
    have sumw : ∑ j, w j=1 := by
      simpa [vecMul_apply,first,dotProduct_one] using (congrFun hw i).trans hz
    refine ⟨Finset.univ,w,sumw,?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ sumw,←hw]; exact vecMul_eq_sum _ _

theorem affine_dimension (ind : LinearIndependent ℝ B.col) (i : D) (first : B.col i = 1) :
    finrank ℝ (affineSpan ℝ (hull B)).direction = Fintype.card D - 1 := by
  classical
  let p : (D → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have hone : (1 : D → ℝ) ∈ affineSpan ℝ (hull B) := (affine_mem_iff B ind i first _).2 rfl
  have dir : (affineSpan ℝ (hull B)).direction = LinearMap.ker p := by
    ext x; rw [AffineSubspace.mem_direction_iff_eq_vsub_right hone]
    change (∃ y ∈ affineSpan ℝ (hull B), x = y - 1) ↔ x i=0
    constructor
    · rintro ⟨y,hy,rfl⟩; have h := (affine_mem_iff B ind i first y).1 hy; simp [h]
    · intro hx; exact ⟨x+1,(affine_mem_iff B ind i first _).2 (by simp [hx]),by simp⟩
  have nonzero : p≠0 := by
    intro e; have h := LinearMap.congr_fun e (1 : D → ℝ)
    exact one_ne_zero (α:=ℝ) h
  rw [dir]; have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nonzero
  rw [Module.finrank_pi] at dim; omega
end MST.Markov
