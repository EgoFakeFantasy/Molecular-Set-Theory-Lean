import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import MSTMath.RealObservation

namespace MST.Control
open Submodule Module
variable {𝕜 V I J : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
variable (P : I → V →ₗ[𝕜] V) (o : J → V) (one : V)

def col : List I → J → V
  | [], j => o j
  | i::w, j => P i (col w j)

def generators (k : ℕ) : Set V := {v | v = one ∨ ∃ w j, w.length ≤ k ∧ col P o w j = v}
def W (k : ℕ) : Submodule 𝕜 V := span 𝕜 (generators P o one k)
def allCols : Submodule 𝕜 V := span 𝕜 {v | v = one ∨ ∃ w j, col P o w j = v}
def grow (S : Submodule 𝕜 V) := S ⊔ ⨆ i, S.map (P i)

theorem W_mono {k l : ℕ} (hle : k ≤ l) : W P o one k ≤ W P o one l := by
  apply span_mono
  rintro v0 (hv | ⟨w,j,h,rfl⟩)
  · subst v0
    exact Or.inl rfl
  · exact Or.inr ⟨w,j,h.trans hle,rfl⟩

theorem W_succ (fixes : ∀ i, P i one = one) (k : ℕ) :
    W P o one (k+1) = grow P (W P o one k) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro v0 (hv | ⟨w,j,hw,rfl⟩)
    · subst v0
      exact le_sup_left (b := ⨆ i, (W P o one k).map (P i)) (subset_span (Or.inl rfl : one ∈ generators P o one k))
    · cases w with
      | nil => exact le_sup_left (b := ⨆ i, (W P o one k).map (P i)) (subset_span (Or.inr ⟨[],j,Nat.zero_le _,rfl⟩ : col P o [] j ∈ generators P o one k))
      | cons i w =>
        have h : w.length ≤ k := by simpa using hw
        have hm : col P o w j ∈ W P o one k :=
          subset_span (Or.inr ⟨w,j,h,rfl⟩ : col P o w j ∈ generators P o one k)
        have hi : (W P o one k).map (P i) ≤ grow P (W P o one k) :=
          (le_iSup (fun t => (W P o one k).map (P t)) i).trans le_sup_right
        exact hi ⟨_,hm,rfl⟩
  · refine sup_le (W_mono P o one (Nat.le_succ k)) (iSup_le fun i => ?_)
    apply map_le_iff_le_comap.mpr
    apply span_le.mpr
    rintro v0 (hv | ⟨w,j,hw,rfl⟩)
    · subst v0
      change P i one ∈ W P o one (k+1)
      rw [fixes]
      exact subset_span (Or.inl rfl : one ∈ generators P o one (k+1))
    · exact subset_span (Or.inr ⟨i::w,j,List.length_cons.trans_le (Nat.succ_le_succ hw),rfl⟩ :
          P i (col P o w j) ∈ generators P o one (k+1))

theorem stationary (fixes : ∀ i, P i one = one) {k}
    (h : W P o one k = W P o one (k+1)) :
    ∀ m, W P o one (k+m) = W P o one k := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    change W P o one ((k+m)+1) = _
    rw [W_succ P o one fixes, ih, ← W_succ P o one fixes, ← h]

theorem stableBy [FiniteDimensional 𝕜 V] (fixes : ∀ i, P i one = one) :
    let b := finrank 𝕜 V - finrank 𝕜 (W P o one 0)
    W P o one b = W P o one (b+1) := by
  let U := W P o one
  let b := finrank 𝕜 V - finrank 𝕜 (U 0)
  change U b = U (b+1)
  by_contra hf
  have inc : ∀ k ≤ b, U k < U (k+1) := by
    intro k hk; apply lt_of_le_of_ne (W_mono P o one (Nat.le_succ k))
    intro he; apply hf
    have h1 := stationary P o one fixes he (b-k)
    have h2 := stationary P o one fixes he (b+1-k)
    rw [show k+(b-k) = b by omega] at h1
    rw [show k+(b+1-k) = b+1 by omega] at h2
    exact h1.trans h2.symm
  have step : ∀ k, k ≤ b+1 → finrank 𝕜 (U 0) + k ≤ finrank 𝕜 (U k) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h := Submodule.finrank_lt_finrank_of_lt (inc k (by omega))
      have h' := ih (by omega)
      omega
  have h := step (b+1) le_rfl
  have b0 := (U 0).finrank_le
  have bl := (U (b+1)).finrank_le
  dsimp [b] at h bl
  omega

theorem P1 [FiniteDimensional 𝕜 V] (fixes : ∀ i, P i one = one) :
    let b := finrank 𝕜 V - finrank 𝕜 (W P o one 0)
    allCols P o one = W P o one b := by
  let b := finrank 𝕜 V - finrank 𝕜 (W P o one 0)
  apply le_antisymm
  · apply span_le.mpr
    rintro v0 (hv | ⟨w,j,rfl⟩)
    · subst v0
      exact subset_span (Or.inl rfl : one ∈ generators P o one b)
    · have h0 : col P o w j ∈ W P o one (b+w.length) := subset_span
        (Or.inr ⟨w,j,by omega,rfl⟩ : col P o w j ∈ generators P o one (b+w.length))
      rw [stationary P o one fixes (k:=b) (stableBy P o one fixes) w.length] at h0
      exact h0
  · apply span_mono
    rintro v0 (hv | ⟨w,j,_,rfl⟩)
    · subst v0
      exact Or.inl rfl
    · exact Or.inr ⟨w,j,rfl⟩

/-- Equality of normalized linear evaluations on the future is already determined by
the finite depth bound. The two linear functionals need not be identical globally. -/
theorem P2 [FiniteDimensional 𝕜 V] (fixes : ∀ i, P i one = one)
    (a b : V →ₗ[𝕜] 𝕜) (norm : a one = b one) :
    (∀ w j, a (col P o w j) = b (col P o w j)) ↔
    (∀ w j, w.length ≤ finrank 𝕜 V - finrank 𝕜 (W P o one 0) →
      a (col P o w j) = b (col P o w j)) := by
  refine ⟨fun h w j _ => h w j, fun h w j => ?_⟩
  let S := LinearMap.ker (a-b)
  have hb : W P o one (finrank 𝕜 V - finrank 𝕜 (W P o one 0)) ≤ S := by
    apply span_le.mpr
    rintro v0 (hv | ⟨v,k,hk,rfl⟩)
    · subst v0
      exact sub_eq_zero.mpr norm
    · exact sub_eq_zero.mpr (h v k hk)
  have hh : col P o w j ∈ allCols P o one :=
    subset_span (Or.inr ⟨w,j,rfl⟩ : col P o w j ∈ {v | v=one ∨ ∃ w j, col P o w j = v})
  rw [P1 P o one fixes] at hh
  exact sub_eq_zero.mp (hb hh)

end MST.Control
