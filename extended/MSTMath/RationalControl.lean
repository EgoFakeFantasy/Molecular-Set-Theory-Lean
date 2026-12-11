import MSTMath.CoordinateBasis
noncomputable section
namespace MST.Control
open Matrix Module Submodule
variable {S D I J : Type*} [Fintype S] [Fintype D]
abbrev liftMatrix {A B : Type*} (M : Matrix A B ℚ) : Matrix A B ℝ := M.map (Rat.castHom ℝ)
abbrev liftColumn {A : Type*} (x : A → ℚ) : A → ℝ := fun i => x i
theorem lift_product {S D E : Type*} [Fintype D] (M : Matrix S D ℚ) (N : Matrix D E ℚ) :
    liftMatrix (M*N) = liftMatrix M * liftMatrix N := Matrix.map_mul
theorem lift_action {S D : Type*} [Fintype D] (M : Matrix S D ℚ) (x : D → ℚ) :
    liftColumn (M *ᵥ x) = liftMatrix M *ᵥ liftColumn x := by
  funext i; simp [liftColumn,liftMatrix,Matrix.mulVec,dotProduct]
theorem lift_one {S : Type*} : liftColumn (1 : S → ℚ) = 1 := by ext i; simp [liftColumn]

theorem lift_independent (B : Matrix S D ℚ) (h : LinearIndependent ℚ B.col) :
    LinearIndependent ℝ (liftMatrix B).col := by
  classical
  have hk : LinearMap.ker (Matrix.toLin' B)=⊥ := LinearMap.ker_eq_bot.2 (Matrix.mulVec_injective_iff.2 h)
  obtain ⟨g,he⟩ := (Matrix.toLin' B).exists_leftInverse_of_injective hk
  have m := congrArg LinearMap.toMatrix' he
  simp only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] at m
  have eqn := congrArg (liftMatrix (A:=D) (B:=D)) m
  rw [lift_product] at eqn
  have idm : liftMatrix (1 : Matrix D D ℚ)=1 := Matrix.map_one _ (by simp) (by simp)
  rw [idm] at eqn
  apply Matrix.mulVec_injective_iff.1
  intro x y xy; have q := congrArg (fun z => liftMatrix (LinearMap.toMatrix' g) *ᵥ z) xy
  simpa only [Matrix.mulVec_mulVec,eqn,Matrix.one_mulVec] using q

variable (P : I → Matrix S S ℚ) (o : J → S → ℚ)
local notation "PF" => (fun i => Matrix.mulVecLin (P i))
local notation "RF" => (fun i => Matrix.mulVecLin (liftMatrix (P i)))
local notation "ro" => (fun j => liftColumn (o j))
theorem lift_word (w : List I) (j : J) :
    liftColumn (col PF o w j) = col RF ro w j := by
  induction w with
  | nil => rfl
  | cons i w ih => exact (lift_action (P i) _).trans (congrArg (fun x => liftMatrix (P i) *ᵥ x) ih)

/-- A rational basis remains independent over the reals and its actual
physical columns span exactly the real future space, even for irrational
distributions. No rationality of the tested distribution is used. -/
theorem lift_basis (B : Matrix S D ℚ)
    (hb : IsColumnBasis P o B) :
    IsColumnBasis (fun i => liftMatrix (P i)) ro (liftMatrix B) := by
  constructor
  · exact lift_independent B hb.1
  · have contains (v) (hv : v ∈ allCols PF o 1) : liftColumn v ∈ span ℝ (Set.range (liftMatrix B).col) := by
      obtain ⟨c,hc,_⟩ := coordinates_unique P o B hb hv
      rw [←(liftMatrix B).range_mulVecLin]
      exact ⟨liftColumn c,(lift_action B c).symm.trans (congrArg liftColumn hc)⟩
    have incl : allCols RF ro 1 ≤ span ℝ (Set.range (liftMatrix B).col) := by
      apply span_le.2; rintro v (eq|⟨w,j,rfl⟩)
      · subst v; rw [←lift_one]; exact contains 1 (subset_span (Or.inl rfl : (1 : S→ℚ) ∈ {v | v=1 ∨ ∃ w j,col PF o w j=v}))
      · rw [←lift_word]; exact contains _ (subset_span (Or.inr ⟨w,j,rfl⟩ : col PF o w j ∈ {v | v=1 ∨ ∃ w j,col PF o w j=v}))
    refine le_antisymm (span_le.2 ?_) incl
    rintro _ ⟨j,rfl⟩
    have h : B.col j ∈ allCols PF o 1 := hb.2 ▸ subset_span (Set.mem_range_self j)
    change liftColumn (B.col j) ∈ allCols RF ro 1
    generalize eq : B.col j = v at h ⊢
    clear eq
    induction h using Submodule.span_induction with
    | mem v hv =>
      rcases hv with eq|⟨w,k,rfl⟩
      · subst v; rw [lift_one]; exact subset_span (Or.inl rfl : (1:S→ℝ) ∈ {v | v=1 ∨ ∃ w j,col RF ro w j=v})
      · rw [lift_word]; exact subset_span (Or.inr ⟨w,k,rfl⟩ : col RF ro w k ∈ {v | v=1 ∨ ∃ w j,col RF ro w j=v})
    | zero => rw [show liftColumn (0:S→ℚ) = 0 from by ext; simp [liftColumn]]; exact (allCols RF ro 1).zero_mem
    | add a b ha hb ia ib => rw [show liftColumn (a+b) = liftColumn a + liftColumn b from by ext; simp [liftColumn]]; exact (allCols RF ro 1).add_mem ia ib
    | smul c a h ih => rw [show liftColumn (c • a) = (c:ℝ) • liftColumn a from by ext; simp [liftColumn,smul_eq_mul]]; exact (allCols RF ro 1).smul_mem (c:ℝ) ih
end MST.Control
