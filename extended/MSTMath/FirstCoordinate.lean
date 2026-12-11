import MSTMath.ControlDimension
noncomputable section
namespace MST.Control
open Matrix Submodule
variable {𝕜 S I J : Type*} [Field 𝕜] [Fintype S]
variable (P : I → Matrix S S 𝕜) (o : J → S → 𝕜)
local notation "F" => (fun i => Matrix.mulVecLin (P i))
/-- The constant column occupies literal position zero; all remaining columns
are original bounded-word readings, in particular over the rationals. -/
theorem make_ordered_basis [Nonempty S] (hu : ∀ i, P i *ᵥ 1=1) :
    ∃ (d : Nat) (B : Matrix S (Fin (d+1)) 𝕜), B.col 0=1 ∧ IsColumnBasis P o B ∧
      ∀ j : Fin d, ∃ (w : List I) (k : J), w.length ≤ Bound F o 1 ∧ col F o w k=B.col j.succ := by
  classical
  obtain ⟨d,B,i,hi,hB,hrest⟩ := make_basis P o hu
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    let e := Equiv.swap (0 : Fin (d+1)) i
    let B' : Matrix S (Fin (d+1)) 𝕜 := Matrix.of fun s k => B s (e k)
    have first : e 0=i := Equiv.swap_apply_left .. 
    have c : B'.col=B.col ∘ e := rfl
    refine ⟨d,B',?_,⟨?_,?_⟩,?_⟩
    · rw [c,Function.comp_apply,first,hi]
    · rw [c]; exact hB.1.comp _ e.injective
    · rw [c,Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ]; exact hB.2
    · intro j; apply hrest (e j.succ)
      exact fun h => Fin.succ_ne_zero j (e.injective (h.trans first.symm))

/-- The normalized update fixes the distinguished first column, with no
positivity assumption on the internal coordinate matrix. -/
theorem update_first {d : Nat} (B : Matrix S (Fin (d+1)) 𝕜) (first : B.col 0=1)
    (hb : IsColumnBasis P o B) (hu : ∀ i,P i *ᵥ 1=1) (i:I) (M : Matrix (Fin (d+1)) (Fin (d+1)) 𝕜)
    (m : P i * B = B * M) : M.col 0 = Pi.single 0 1 := by
  apply Matrix.mulVec_injective_iff.2 hb.1
  have h := congrArg (fun N : Matrix S (Fin (d+1)) 𝕜 => N.col 0) m
  change P i *ᵥ B.col 0 = B *ᵥ M.col 0 at h
  rw [first,hu] at h
  rw [←h]; ext s
  simpa [mulVec,dotProduct,Pi.single_apply] using (congrFun first s).symm

/-- On the hyperplane z(0)=1 the tail of zM is the indicated affine map. -/
theorem affine_tail {d : Nat} (M : Matrix (Fin (d+1)) (Fin (d+1)) 𝕜)
    (z : Fin (d+1)→𝕜) (h0 : z 0=1) (j : Fin d) :
    (z ᵥ* M) j.succ = M 0 j.succ +
      ((fun k : Fin d => z k.succ) ᵥ* Matrix.of (fun k l : Fin d => M k.succ l.succ)) j := by
  rw [vecMul_apply,dotProduct,Fin.sum_univ_succ,h0,one_mul]; rfl
end MST.Control
