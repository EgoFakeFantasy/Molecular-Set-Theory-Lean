import MSTMath.ControlSpace

namespace MST.Markov
open Matrix Module
variable {S T U : Type*} [Fintype S] [Fintype T] [Fintype U]

/-- Row orientation; the sum equation is equivalent to rows multiplying the ones column to one. -/
def Stochastic (P : Matrix S T ℝ) : Prop := (∀ i j, 0 ≤ P i j) ∧ P *ᵥ 1 = 1
def Distribution (S : Type*) [Fintype S] := {v : S → ℝ // (∀ i, 0 ≤ v i) ∧ v ⬝ᵥ 1 = 1}

/-- Actual stochastic action on normalized real distributions, not a set of syntactic states. -/
noncomputable def step (P : Matrix S T ℝ) (p : Stochastic P) (x : Distribution S) :
    Distribution T := by
  refine ⟨x.val ᵥ* P,?_,?_⟩
  · intro j
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (x.property.1 i) (p.1 i j))
  · rw [← dotProduct_mulVec, p.2, x.property.2]

theorem step_id [DecidableEq S] (p : Stochastic (1 : Matrix S S ℝ)) (x : Distribution S) :
    step 1 p x = x := Subtype.ext (vecMul_one _)
theorem step_comp (P : Matrix S T ℝ) (Q : Matrix T U ℝ) (p : Stochastic P) (q : Stochastic Q)
    (pq : Stochastic (P*Q)) (x : Distribution S) :
    step Q q (step P p x) = step (P*Q) pq x := Subtype.ext (vecMul_vecMul _ _ _)
omit [Fintype S] in
theorem stochastic_comp (P : Matrix S T ℝ) (Q : Matrix T U ℝ) (p : Stochastic P) (q : Stochastic Q) :
    Stochastic (P * Q) := by
  constructor
  · intro i j; exact Finset.sum_nonneg (fun k _ => mul_nonneg (p.1 i k) (q.1 k j))
  · rw [← mulVec_mulVec,q.2,p.2]
theorem stochastic_id [DecidableEq S] : Stochastic (1 : Matrix S S ℝ) := by
  exact ⟨fun i j => by by_cases h : i=j <;> simp [Matrix.one_apply,h],one_mulVec _⟩

variable {I J : Type*} (P : I → Matrix S S ℝ) (hp : ∀ i, Stochastic (P i)) (o : J → S → ℝ)
noncomputable def after (x : Distribution S) : List I → Distribution S
  | [] => x
  | i::w => after (step (P i) (hp i) x) w
theorem observed (x : Distribution S) (w : List I) (j : J) :
    (after P hp x w).val ⬝ᵥ o j =
      x.val ⬝ᵥ Control.col (fun i => (P i).mulVecLin) o w j := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => exact (ih (step _ (hp i) x)).trans (dotProduct_mulVec _ _ _).symm

def future (x y : Distribution S) :=
  ∀ w j, (after P hp x w).val ⬝ᵥ o j = (after P hp y w).val ⬝ᵥ o j

theorem finite_words (x y : Distribution S) :
    future P hp o x y ↔ ∀ w j,
    w.length ≤ Fintype.card S -
      finrank ℝ (Control.W (fun i => (P i).mulVecLin) o 1 0) →
    (after P hp x w).val ⬝ᵥ o j = (after P hp y w).val ⬝ᵥ o j := by
  simp only [future,observed]
  let a := dotProductBilin ℝ ℝ x.val
  let b := dotProductBilin ℝ ℝ y.val
  have hn : a 1 = b 1 := x.property.2.trans y.property.2.symm
  simpa only [Module.finrank_pi,a,b,dotProductBilin_apply_apply] using
    Control.P2 (fun i => (P i).mulVecLin) o 1 (fun i => (hp i).2) a b hn

theorem future_update {x y : Distribution S} (h : future P hp o x y) (i : I) :
    future P hp o (step _ (hp i) x) (step _ (hp i) y) := fun w j => h (i::w) j
theorem greatest (E : Distribution S → Distribution S → Prop)
    (now : ∀ x y, E x y → ∀ j, x.val ⬝ᵥ o j = y.val ⬝ᵥ o j)
    (pres : ∀ x y, E x y → ∀ i, E (step _ (hp i) x) (step _ (hp i) y))
    {x y} (e : E x y) : future P hp o x y := by
  intro w
  induction w generalizing x y with
  | nil => exact now x y e
  | cons i w ih => exact ih (pres x y e i)

variable {D : Type*} [Fintype D] (B : Matrix S D ℝ)
def hull : Set (D → ℝ) := {z | ∃ x : Distribution S, x.val ᵥ* B = z}
omit [Fintype D] in
theorem hull_coefficients (z : D → ℝ) :
    z ∈ hull B ↔ ∃ p : S → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
        z = ∑ i, p i • B i := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property.1,(dotProduct_one _).symm.trans x.property.2,vecMul_eq_sum _ _⟩
  · rintro ⟨p,hp,h1,rfl⟩
    exact ⟨⟨p,hp,(dotProduct_one p).trans h1⟩,vecMul_eq_sum _ _⟩

/-- Coordinate action really maps the convex hull into itself, without assuming
a stochastic coordinate matrix. Multiplication is in the row convention. -/
theorem hull_update (R : Matrix S S ℝ) (r : Stochastic R) (A : Matrix D D ℝ)
    (eqn : R*B=B*A) {z} (hz : z ∈ hull B) : z ᵥ* A ∈ hull B := by
  obtain ⟨x,rfl⟩ := hz
  exact ⟨step R r x, (vecMul_vecMul _ _ _).trans
    ((congrArg (fun C => x.val ᵥ* C) eqn).trans (vecMul_vecMul _ _ _).symm)⟩
end MST.Markov
