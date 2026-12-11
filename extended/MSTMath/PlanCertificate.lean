import MSTMath.RationalPlan
namespace MST.Plan
open Matrix Module Submodule Elim
variable {S I J : Type*} [Fintype S]
variable (P : I → Matrix S S ℚ) (o : J → S → ℚ)
local notation "F" => (fun i => Matrix.mulVecLin (P i))
local notation "ν" => value P o

/-- A portable, entirely rational certificate. No Lean proofs or closures
are required as input to the verifier. -/
structure Certificate (S I J : Type*) where
  d : Nat
  tag : Fin d → Tag I J
  B : Matrix S (Fin d) ℚ
  L : Matrix (Fin d) S ℚ
  act : I → Matrix (Fin d) (Fin d) ℚ
  read : J → Fin d → ℚ

variable (C : Certificate S I J)
def Valid :=
  (∃ i, i.val = 0 ∧ (C.tag i).isNone) ∧
  (∀ i, C.B.col i = ν (C.tag i)) ∧
  C.L * C.B = 1 ∧
  (∀ j, C.B *ᵥ C.read j = o j) ∧
  (∀ i, C.B * C.act i = P i * C.B)
def verify [Fintype I] [Fintype J] : Bool :=
  decide ((∃ i, i.val = 0 ∧ (C.tag i).isNone) ∧
  (∀ i, C.B.col i = ν (C.tag i)) ∧
  C.L * C.B = 1 ∧
  (∀ j, C.B *ᵥ C.read j = o j) ∧
  (∀ i, C.B * C.act i = P i * C.B))

theorem verify_iff [Fintype I] [Fintype J] : verify P o C = true ↔ Valid P o C := by
  rw [verify,decide_eq_true_eq]; rfl

theorem certified (h : Valid P o C) :
    Control.IsColumnBasis P o C.B ∧ ∃ i, i.val=0 ∧ C.B.col i=1 := by
  obtain ⟨⟨i,hi,ki⟩,labels,left,reads,acts⟩ := h
  have one : C.B.col i = 1 := by rw [labels,Option.isNone_iff_eq_none.1 ki]; rfl
  refine ⟨⟨?_,?_⟩,i,hi,one⟩
  · apply Matrix.mulVec_injective_iff.1
    intro x y xy
    have e := congrArg C.L.mulVec xy
    simpa only [mulVec_mulVec,left,one_mulVec] using e
  · apply le_antisymm
    · apply span_le.2
      rintro _ ⟨k,rfl⟩
      rw [labels]; cases C.tag k with
      | none => exact subset_span (Or.inl rfl : (1:S→ℚ) ∈ {v | v=1 ∨ ∃ w j,Control.col F o w j=v})
      | some t =>
        exact subset_span (Or.inr ⟨t.1,t.2,rfl⟩ :
          Control.col F o t.1 t.2 ∈ {v | v=1 ∨ ∃ w j,Control.col F o w j=v})
    · rw [←C.B.range_mulVecLin]
      apply Control.least_invariant
      · exact ⟨Pi.single i 1,(C.B.mulVec_single_one i).trans one⟩
      · exact fun j => ⟨C.read j,reads j⟩
      · rintro a _ ⟨y,rfl⟩
        refine ⟨C.act a *ᵥ y,?_⟩
        change C.B *ᵥ C.act a *ᵥ y = P a *ᵥ C.B *ᵥ y
        rw [mulVec_mulVec,mulVec_mulVec,acts]

theorem real_certificate (h : Valid P o C) :
    Control.IsColumnBasis (fun i => Control.liftMatrix (P i)) (fun j => Control.liftColumn (o j))
      (Control.liftMatrix C.B) := Control.lift_basis P o C.B (certified P o C h).1

variable [DecidableEq S] (T : Table S I J)
def exportLeft := Matrix.of fun i s => T.coeff i (Pi.single s 1)

theorem left_apply (x : S → ℚ) (i : Fin T.dim) :
    (exportLeft T *ᵥ x) i = T.coeff i x := by
  let m : (S → ℚ) →ₗ[ℚ] Fin T.dim → ℚ := LinearMap.pi T.coeff
  have same : exportLeft T = LinearMap.toMatrix' m := by
    ext j s; exact (LinearMap.toMatrix'_apply m j s).symm
  rw [same,LinearMap.toMatrix'_mulVec]
  rfl

def exportProof : Certificate S I J where
  d := T.dim
  tag := T.tag
  B := tableau P o T
  L := exportLeft T
  act i := exportLeft T * (P i * tableau P o T)
  read j := exportLeft T *ᵥ o j

theorem reco (ok : dual ν T) {x : S → ℚ} (h : x ∈ space ν T) :
    tableau P o T *ᵥ exportLeft T *ᵥ x = x := by
  ext s
  have e := congrFun (reconstruct ν T ok h) s
  change ∑ i, ν (T.tag i) s * (exportLeft T *ᵥ x) i = x s
  simp only [left_apply]
  simpa [Finset.sum_apply,mul_comm,Elim.col] using e

theorem exported (ok : dual ν T) (first : keptFirst T none)
    (hb : Control.IsColumnBasis P o (tableau P o T))
    (hu : ∀ i, P i *ᵥ 1 = 1) : Valid P o (exportProof P o T) := by
  obtain ⟨p,f⟩ := first
  refine ⟨⟨⟨0,p⟩,rfl,?_⟩, fun _ => rfl,?_,?_,?_⟩
  · change (T.tag ⟨0,p⟩).isNone; rw [f]; rfl
  · change exportLeft T * tableau P o T = 1
    ext i j
    change (exportLeft T *ᵥ Elim.col ν T j) i = (1: Matrix (Fin T.dim) (Fin T.dim) ℚ) i j
    rw [left_apply,ok,Matrix.one_apply]
  · intro j
    apply reco P o T ok
    change _ ∈ span ℚ (Set.range (tableau P o T).col)
    rw [hb.2]; exact subset_span (Or.inr ⟨[],j,rfl⟩ : o j ∈ {v | v=1 ∨ ∃ w j,Control.col F o w j=v})
  · intro i
    change tableau P o T * (exportLeft T * (P i * tableau P o T)) = _
    ext s j
    have hx : P i *ᵥ (tableau P o T).col j ∈ space ν T := by
      change _ ∈ span ℚ (Set.range (tableau P o T).col)
      rw [hb.2]
      apply Control.all_invariant F o 1 hu i
      rw [←hb.2]
      exact subset_span (Set.mem_range_self _)
    exact congrFun (reco P o T ok hx) s

theorem built_and_accepted [Fintype I] [Fintype J]
    (s₀ : S) (slots : List S) (letters : List I) (reads : List J)
    (hu : ∀ i, P i *ᵥ 1 = 1)
    (allS : ∀ s, s ∈ slots) (allI : ∀ i, i ∈ letters) (allJ : ∀ j, j ∈ reads) :
    verify P o (exportProof P o (solve P o s₀ slots letters reads)) = true := by
  have k := exact_solution P o s₀ slots letters reads hu allS allI allJ
  exact (verify_iff _ _ _).2 (exported P o _ (good _ _ _ _ _ _ _) k.2.1 k.1 hu)
end MST.Plan
