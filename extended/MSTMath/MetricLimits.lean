import MSTMath.RealObservation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MST.RealObservation
variable {X Y Z V W U : Type*}

/-- O9 only needs a triangle inequality in the last space. -/
theorem O9 (c : X → Y) (d : Y → Z) (α : X → V) (β : Y → W) (γ : Z → U)
    (a : V → W) (b : W → U) (ρ : W → W → ℝ) (σ : U → U → ℝ)
    (triangle : ∀ x y z, σ x z ≤ σ x y + σ y z)
    (δ ε L : ℝ) (hL : 0 ≤ L)
    (lip : ∀ x y, σ (b x) (b y) ≤ L * ρ x y)
    (h : ∀ x, ρ (β (c x)) (a (α x)) ≤ δ) (k : ∀ y, σ (γ (d y)) (b (β y)) ≤ ε)
    (x : X) : σ (γ (d (c x))) (b (a (α x))) ≤ ε + L*δ :=
  (triangle _ (b (β (c x))) _).trans
    (add_le_add (k _) ((lip _ _).trans (mul_le_mul_of_nonneg_left (h _) hL)))

structure Budget where
  factor : ℝ
  error : ℝ
  factor_nonneg : 0 ≤ factor
  error_nonneg : 0 ≤ error

namespace Budget
noncomputable def unit : Budget := ⟨1,0,le_of_lt zero_lt_one,le_rfl⟩
noncomputable def followed (a b : Budget) : Budget :=
  ⟨b.factor*a.factor,b.error+b.factor*a.error,
    mul_nonneg b.factor_nonneg a.factor_nonneg,
    add_nonneg b.error_nonneg (mul_nonneg b.factor_nonneg a.error_nonneg)⟩
theorem assoc (a b c : Budget) : (a.followed b).followed c = a.followed (b.followed c) := by
  simp [followed,mul_assoc,mul_add,add_assoc]
theorem identities (a : Budget) : unit.followed a = a ∧ a.followed unit = a := by
  simp [followed,unit]
end Budget

/-- Equilateral triangle in a two-plane of R^4. Working with squared
distances avoids irrational coordinate choices. -/
abbrev Point := ℝ × ℝ × ℝ × ℝ
noncomputable def dist2 (p q : Point) : ℝ :=
  (p.1-q.1)^2+(p.2.1-q.2.1)^2+(p.2.2.1-q.2.2.1)^2+(p.2.2.2-q.2.2.2)^2

noncomputable def tri (e : ℝ) : Option Bool → Point
  | none => (0,0,0,0)
  | some false => (2*e,0,0,0)
  | some true => (e,e,e,e)

theorem equilateral (e : ℝ) (i j : Option Bool) (h : i ≠ j) :
    dist2 (tri e i) (tri e j) = (2*e)^2 := by
  rcases i with _ | (_|_) <;> rcases j with _ | (_|_) <;>
    first | contradiction | simp [dist2,tri] <;> ring

theorem euclidean_obstruction {e : ℝ} (he : 0 < e) :
    ¬ ∃ z, ∀ i, dist2 z (tri e i) ≤ e^2 := by
  rintro ⟨⟨w,x,y,z⟩,h⟩
  have h0 := h none; have h1 := h (some false); have h2 := h (some true)
  simp only [dist2,tri,sub_zero] at h0 h1 h2
  linarith [sq_nonneg (w-e), sq_nonneg (3*x-e), sq_nonneg (3*y-e),
    sq_nonneg (3*z-e), sq_pos_of_pos he]

theorem unbounded_exact : fits (id : ℝ → ℝ) id 0 id ∧ ¬ BddAbove (Set.range (id : ℝ → ℝ)) := by
  constructor
  · intro x; simp
  · rintro ⟨r,h⟩
    have e : r+1 ≤ r := h ⟨r+1,rfl⟩
    linarith

theorem nontransitive {e : ℝ} (he : 0 < e) :
    |0-e| ≤ e ∧ |e-2*e| ≤ e ∧ ¬ |0-2*e| ≤ e := by
  rw [abs_le,abs_le,abs_le]
  constructor
  · constructor <;> linarith
  · constructor
    · constructor <;> linarith
    · intro h; linarith [h.1]

noncomputable def sample : Option Bool → ℝ
  | none => 0
  | some false => 1
  | some true => 2

theorem no_coarsest :
    (∃ g, fits (fun x : Option Bool => x == some true) sample (1/2) g) ∧
    (∃ g, fits (fun x : Option Bool => x.isSome) sample (1/2) g) ∧
    (∀ c : Option Bool → Y, c none = c (some false) → c (some false) = c (some true) →
      ¬ ∃ g, fits c sample (1/2) g) := by
  refine ⟨⟨fun x => if x then 2 else 1/2,?_⟩, ⟨fun x => if x then 3/2 else 0,?_⟩,?_⟩
  · rintro (_|(_|_)) <;> norm_num [sample,abs_le]
  · rintro (_|(_|_)) <;> norm_num [sample,abs_le]
  · rintro c h k ⟨g,hg⟩
    have p := pair_of_fits _ _ hg _ _ (h.trans k)
    norm_num [sample] at p

/-- Ordinary scalar readings acting diagonally commute. This only uses a
commutative scalar multiplication, not any postulated operator theory. -/
theorem diagonal_commutes {R : Type*} [CommSemiring R] (ι : ℝ → R)
    (a b : X → ℝ) (ψ : X → R) :
    (fun x => ι (a x) * (ι (b x) * ψ x)) = fun x => ι (b x) * (ι (a x) * ψ x) :=
  funext fun _ => mul_left_comm _ _ _

end MST.RealObservation
