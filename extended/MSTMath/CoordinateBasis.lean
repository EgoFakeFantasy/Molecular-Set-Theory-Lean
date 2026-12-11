import MSTMath.ExactControl
noncomputable section
namespace MST.Control
open Matrix Module Submodule
variable {𝕜 S D I J : Type*} [Field 𝕜] [Fintype S] [Fintype D]
variable (P : I → Matrix S S 𝕜) (o : J → S → 𝕜)
local notation "F" => (fun i => Matrix.mulVecLin (P i))
variable (B : Matrix S D 𝕜)
def IsColumnBasis := LinearIndependent 𝕜 B.col ∧ span 𝕜 (Set.range B.col) = allCols F o 1

theorem coordinates_unique (hb : IsColumnBasis P o B) {w : S → 𝕜} (hw : w ∈ allCols F o 1) :
    ∃! c, B *ᵥ c = w := by
  rw [←hb.2, ←B.range_mulVecLin] at hw
  obtain ⟨c,hc⟩ := hw
  exact ⟨c,hc,fun c' h' => Matrix.mulVec_injective_iff.2 hb.1 (h'.trans hc.symm)⟩

theorem P7 (hu : ∀ i, P i *ᵥ 1 = 1) (hb : IsColumnBasis P o B) (i : I) :
    ∃! M : Matrix D D 𝕜, P i * B = B * M := by
  have column (j : D) : ∃! c, B *ᵥ c = P i *ᵥ B.col j := by
    apply coordinates_unique P o B hb
    apply all_invariant F o 1 hu i
    rw [←hb.2]; exact subset_span (Set.mem_range_self j)
  let c := fun j => (column j).choose
  refine ⟨Matrix.of (fun a j => c j a),?_,?_⟩
  · ext a j
    exact (congrFun (column j).choose_spec.1 a).symm
  · intro M eqn; ext a j
    apply congrFun (f:=M.col j) (g:=c j)
    apply (column j).choose_spec.2
    ext v; exact (congrArg (fun N : Matrix S D 𝕜 => N v j) eqn).symm

theorem read_coordinates (hb : IsColumnBasis P o B) (j : J) : ∃! c, B *ᵥ c = o j := by
  apply coordinates_unique P o B hb
  exact subset_span (Or.inr ⟨[],j,rfl⟩ : o j ∈ {v | v=1 ∨ ∃ w j,col F o w j=v})

/-- This is existence, not a basis assumed as an input to the reconstruction.
Every nondistinguished column comes with an actual short word. -/
theorem make_basis [Nonempty S] (hu : ∀ i, P i *ᵥ 1=1) :
    ∃ (d : Nat) (B : Matrix S (Fin d) 𝕜) (first : Fin d), B.col first = 1 ∧
      IsColumnBasis P o B ∧ ∀ j≠first, ∃ (w : List I) (k : J), w.length ≤ Bound F o 1 ∧ col F o w k = B.col j := by
  classical
  have nz : (1 : S → 𝕜) ≠ 0 := one_ne_zero
  obtain ⟨X,h1,hgen,hli,hs⟩ := actual_basis F o 1 hu nz
  letI := hli.finite
  letI := Fintype.ofFinite X
  let e := Fintype.equivFin X
  let B : Matrix S (Fin (Fintype.card X)) 𝕜 := Matrix.of (fun s j => (e.symm j).val s)
  let fst := e ⟨1,h1⟩
  have colEq (j) : B.col j = (e.symm j).val := rfl
  have first : B.col fst = 1 := by simp [colEq,fst]
  have ran : Set.range B.col = X := by
    ext v; constructor
    · rintro ⟨j,rfl⟩; exact (e.symm j).property
    · intro hx; exact ⟨e ⟨v,hx⟩,by simp [colEq]⟩
  refine ⟨_,B,fst,first,⟨hli.comp _ e.symm.injective,by rw [ran]; exact hs⟩,?_⟩
  intro j ne
  rcases hgen (e.symm j).property with eq|good
  · have same : e.symm j = ⟨1,h1⟩ := Subtype.ext eq
    exact (ne (by dsimp [fst]; rw [←same,e.apply_symm_apply])).elim
  · exact good
end MST.Control
