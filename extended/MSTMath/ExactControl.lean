import MSTMath.Markov
import Mathlib.LinearAlgebra.Basis.VectorSpace
noncomputable section
namespace MST.Control
open Module Submodule
variable {𝕜 V I J : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
variable (P : I → V →ₗ[𝕜] V) (o : J → V) (u : V)
theorem all_invariant (hu : ∀ i, P i u = u) (i : I) :
    allCols P o u ≤ (allCols P o u).comap (P i) := by
  apply span_le.2
  rintro v (eq|⟨w,j,rfl⟩)
  · subst v; change P i u ∈ allCols P o u
    rw [hu]; exact subset_span (Or.inl rfl : u ∈ {v | v=u ∨ ∃ w j,col P o w j=v})
  · exact subset_span (Or.inr ⟨i::w,j,rfl⟩ : P i (col P o w j) ∈ {v | v=u ∨ ∃ w j,col P o w j=v})
theorem least_invariant (Z : Submodule 𝕜 V) (one : u ∈ Z) (reads : ∀ j, o j ∈ Z)
    (stable : ∀ i, Z ≤ Z.comap (P i)) : allCols P o u ≤ Z := by
  apply span_le.2; rintro v (eq|⟨w,j,rfl⟩)
  · subst v; exact one
  · induction w with
    | nil => exact reads j
    | cons i w ih => exact stable i ih

def Bound [FiniteDimensional 𝕜 V] := finrank 𝕜 V-finrank 𝕜 (W P o u 0)
/-- Choose actual bounded-word columns, forcing the distinguished constant
into the basis before extending. Works over the original coefficient field. -/
theorem actual_basis [FiniteDimensional 𝕜 V] (hu : ∀ i, P i u = u) (nz : u ≠ 0) :
    ∃ X : Set V, u ∈ X ∧ X ⊆ generators P o u (Bound P o u) ∧
      LinearIndependent 𝕜 ((↑) : X → V) ∧ span 𝕜 X = allCols P o u := by
  have hi : LinearIndepOn 𝕜 id {u} := (linearIndepOn_singleton_iff 𝕜).2 nz
  have sub : ({u}:Set V) ⊆ generators P o u (Bound P o u) := by
    intro y h; cases Set.mem_singleton_iff.1 h; exact Or.inl rfl
  obtain ⟨X,hx,inc,sp,is⟩ := exists_linearIndepOn_id_extension hi sub
  refine ⟨X,inc (Set.mem_singleton u),hx,is.linearIndependent_restrict,?_⟩
  rw [P1 P o u hu]
  exact le_antisymm (span_mono hx) (span_le.2 sp)

/-- The annihilator refers to genuine linear measurements; the invariant
space itself is generated without quantifying over pairs of distributions. -/
theorem annihilator {L : Type*} [AddCommGroup L] [Module 𝕜 L] (f g : V →ₗ[𝕜] L) (norm : f u = g u) :
    (∀ w j, f (col P o w j) = g (col P o w j)) ↔ allCols P o u ≤ LinearMap.ker (f-g) := by
  constructor
  · intro h; apply span_le.2; rintro v (eq|⟨w,j,rfl⟩)
    · subst v; exact sub_eq_zero.mpr norm
    · exact sub_eq_zero.mpr (h w j)
  · intro h w j
    exact sub_eq_zero.mp (h (subset_span (Or.inr ⟨w,j,rfl⟩ :
      col P o w j ∈ {v | v=u ∨ ∃ w j,col P o w j=v})))

end MST.Control
namespace MST.Markov
open Matrix Module Submodule
variable {S I J : Type*} [Fintype S]
variable (P : I → Matrix S S ℝ) (hp : ∀ i, Stochastic (P i)) (o : J → S → ℝ)
theorem P2_annihilator (x y : Distribution S) :
    future P hp o x y ↔ ∀ v ∈ Control.allCols (fun i => (P i).mulVecLin) o 1,
      (x.val-y.val) ⬝ᵥ v=0 := by
  let a := dotProductBilin ℝ ℝ x.val
  let b := dotProductBilin ℝ ℝ y.val
  have h1 : a 1 = b 1 := x.property.2.trans y.property.2.symm
  simpa only [future,observed,a,b,dotProductBilin_apply_apply,SetLike.le_def,LinearMap.mem_ker,LinearMap.sub_apply,sub_dotProduct] using
    (Control.annihilator (fun i => (P i).mulVecLin) o 1 a b h1)
end MST.Markov
