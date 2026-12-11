import MSTMath.PlanCertificate
import MSTMath.ControlFactor

namespace MST.Plan
open Matrix Module MST.Markov MST.Control MST.Elim
variable {S I J : Type*} [Fintype S]
variable (P : I → Matrix S S ℚ) (o : J → S → ℚ)
variable (T : Table S I J) (x y : S → ℚ)
local notation "F" => (fun i => Matrix.mulVecLin (P i))
local notation "ν" => value P o
local notation "RP" => (fun i => liftMatrix (P i))
local notation "RO" => (fun j => liftColumn (o j))

def testTag (a : Tag I J) : Tag I J :=
  if x ⬝ᵥ ν a = y ⬝ᵥ ν a then none else a

def distinguish : Option (List I × J) :=
  (List.finRange T.dim).findSome? fun i => testTag P o x y (T.tag i)

theorem distinguish_none (mass : x ⬝ᵥ 1 = y ⬝ᵥ 1) :
    distinguish P o T x y = none ↔ x ᵥ* tableau P o T = y ᵥ* tableau P o T := by
  rw [distinguish,List.findSome?_eq_none_iff,funext_iff]
  constructor
  · intro h i
    have k := h i (by simp)
    change x ⬝ᵥ ν (T.tag i) = y ⬝ᵥ ν (T.tag i)
    unfold testTag at k
    split at k
    · assumption
    · rw [k]; exact mass
  · intro h i _
    have k : x ⬝ᵥ ν (T.tag i) = y ⬝ᵥ ν (T.tag i) := h i
    simp [testTag,k]

theorem distinguish_some (bound : ∀ i, width (T.tag i) ≤ Bound F o 1)
    {w : List I} {j : J} (h : distinguish P o T x y = some (w,j)) :
    w.length ≤ Bound F o 1 ∧ x ⬝ᵥ Control.col F o w j ≠ y ⬝ᵥ Control.col F o w j := by
  obtain ⟨i,_,hi⟩ := List.exists_of_findSome?_eq_some h
  unfold testTag at hi
  split at hi
  · contradiction
  · rename_i ne
    have l := bound i
    rw [hi] at l ne
    exact ⟨l,ne⟩

theorem real_dot (a : S → ℚ) : liftColumn x ⬝ᵥ liftColumn a = ((x ⬝ᵥ a : ℚ) : ℝ) := by
  simp [liftColumn,dotProduct]

variable (hp : ∀ i:I, Stochastic (liftMatrix (P i))) (u v : Distribution S)
variable (hx : u.val = liftColumn x) (hy : v.val = liftColumn y)

include hx hy in
theorem expectation_eq (w : List I) (j : J) :
    (after RP hp u w).val ⬝ᵥ RO j = (after RP hp v w).val ⬝ᵥ RO j ↔
    x ⬝ᵥ Control.col F o w j = y ⬝ᵥ Control.col F o w j := by
  rw [observed RP hp RO,observed RP hp RO,←lift_word, hx,hy,real_dot,real_dot]
  exact Rat.cast_inj

include hx hy in
theorem distinguish_real (basis : IsColumnBasis P o (tableau P o T)) :
    distinguish P o T x y = none ↔ future RP hp RO u v := by
  have hm : x ⬝ᵥ 1 = y ⬝ᵥ 1 := by
    have k := u.property.2.trans v.property.2.symm
    rw [hx,hy,←lift_one,real_dot,real_dot] at k
    exact Rat.cast_injective k
  rw [distinguish_none _ _ _ _ _ hm,←P3_class RP hp RO _ (lift_basis P o _ basis)]
  rw [Subtype.ext_iff]
  change _ ↔ u.val ᵥ* liftMatrix (tableau P o T) = v.val ᵥ* liftMatrix (tableau P o T)
  rw [funext_iff,funext_iff,hx,hy]
  apply forall_congr'
  intro i
  change (x ⬝ᵥ ν (T.tag i) = y ⬝ᵥ ν (T.tag i)) ↔
    liftColumn x ⬝ᵥ liftColumn (ν (T.tag i)) = liftColumn y ⬝ᵥ liftColumn (ν (T.tag i))
  rw [real_dot,real_dot]
  exact Rat.cast_inj.symm

include hx hy in
theorem P9 (s₀ : S) (slots : List S) (letters : List I) (reads : List J)
    (hu : ∀ i, P i *ᵥ 1 = 1)
    (allS : ∀ s, s ∈ slots) (allI : ∀ i, i ∈ letters) (allJ : ∀ j, j ∈ reads) :
    let r := distinguish P o (solve P o s₀ slots letters reads) x y
    (r = none ↔ future RP hp RO u v) ∧
    ∀ w j, r = some (w,j) → w.length ≤ Bound F o 1 ∧
      (after RP hp u w).val ⬝ᵥ RO j ≠ (after RP hp v w).val ⬝ᵥ RO j := by
  have good := exact_solution P o s₀ slots letters reads hu allS allI allJ
  refine ⟨distinguish_real P o _ x y hp u v hx hy good.1,?_⟩
  intro w j h
  obtain ⟨l,ne⟩ := distinguish_some P o _ x y good.2.2 h
  exact ⟨l,fun k => ne ((expectation_eq P o x y hp u v hx hy w j).1 k)⟩
end MST.Plan
