import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.CompleteField
import Mathlib.Tactic.Linarith

namespace MST.RealObservation
universe u v
variable {X : Type u} {Y : Type v} (c : X → Y) (a : X → ℝ)

def vals (y : Y) : Set ℝ := {r | ∃ x, c x = y ∧ a x = r}
def pair (e : ℝ) : Prop := ∀ x x', c x = c x' → |a x - a x'| ≤ 2*e
def fits (e : ℝ) (g : Y → ℝ) : Prop := ∀ x, |a x - g (c x)| ≤ e
noncomputable def mid (y : Y) : ℝ := by
  classical
  exact if (vals c a y).Nonempty then (sSup (vals c a y) + sInf (vals c a y)) / 2 else 0

theorem pair_of_fits {e : ℝ} {g : Y → ℝ} (h : fits c a e g) : pair c a e := by
  intro x z hcz
  have h1 := abs_le.mp (h x); have h2 := abs_le.mp (h z)
  rw [hcz] at h1
  exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩

theorem bounds {e : ℝ} (h : pair c a e) {y : Y} (hne : (vals c a y).Nonempty) :
    BddBelow (vals c a y) ∧ BddAbove (vals c a y) := by
  obtain ⟨_, x, hx, rfl⟩ := hne
  constructor
  · refine ⟨a x - 2*e,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    linarith [(abs_le.mp (h x z (hx.trans hz.symm))).2]
  · refine ⟨a x + 2*e,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    linarith [(abs_le.mp (h z x (hz.trans hx.symm))).2]

theorem diam_bound {e : ℝ} (h : pair c a e) {y : Y} (hne : (vals c a y).Nonempty) :
    sSup (vals c a y) ≤ sInf (vals c a y) + 2*e := by
  apply csSup_le hne
  rintro _ ⟨x,hx,rfl⟩
  have hl : a x - 2*e ≤ sInf (vals c a y) := by
    apply le_csInf hne
    rintro _ ⟨z,hz,rfl⟩
    linarith [(abs_le.mp (h x z (hx.trans hz.symm))).2]
  linarith

/-- Exact allowed interval for every nonempty fibre; empty fibres are unconstrained. -/
theorem all_solutions {e : ℝ} (h : pair c a e) (g : Y → ℝ) :
    fits c a e g ↔ ∀ y, (vals c a y).Nonempty →
    sSup (vals c a y) - e ≤ g y ∧ g y ≤ sInf (vals c a y) + e := by
  constructor
  · intro hf y hy
    constructor
    · have hb : sSup (vals c a y) ≤ g y + e := by
        apply csSup_le hy
        rintro _ ⟨x,hx,rfl⟩
        have hh := (abs_le.mp (hf x)).2; rw [hx] at hh; linarith
      linarith
    · have hb : g y - e ≤ sInf (vals c a y) := by
        apply le_csInf hy
        rintro _ ⟨x,hx,rfl⟩
        have hh := (abs_le.mp (hf x)).1; rw [hx] at hh; linarith
      linarith
  · intro hr x
    have hm : a x ∈ vals c a (c x) := ⟨x,rfl,rfl⟩
    have hn := Set.nonempty_of_mem hm
    obtain ⟨lo,hi⟩ := bounds c a h hn
    have h1 := csInf_le lo hm; have h2 := le_csSup hi hm
    obtain ⟨h3,h4⟩ := hr (c x) hn
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem midpoint_fits {e : ℝ} (h : pair c a e) : fits c a e (mid c a) := by
  apply (all_solutions c a h _).mpr
  intro y hn
  rw [mid, ite_eq_left hn]
  have hd := diam_bound c a h hn
  constructor <;> linarith

theorem O2 (e : ℝ) : (∃ g, fits c a e g) ↔ pair c a e :=
  ⟨fun ⟨_,h⟩ => pair_of_fits c a h, fun h => ⟨_,midpoint_fits c a h⟩⟩

/-- Insert zero so that the observable diameter of an empty source is zero. -/
def deviations : Set ℝ := insert 0 {r | ∃ x z, c x = c z ∧ |a x - a z| = r}
noncomputable def diameter : Option ℝ := by
  classical
  exact if BddAbove (deviations c a) then some (sSup (deviations c a)) else none

theorem O3_finite (hb : BddAbove (deviations c a)) :
    let r := sSup (deviations c a) / 2
    IsLeast {e : ℝ | 0 ≤ e ∧ ∃ g, fits c a e g} r ∧ fits c a r (mid c a) := by
  let S := deviations c a
  have hz : (0:ℝ) ∈ S := Set.mem_insert _ _
  have h0 := le_csSup hb hz
  have hp : pair c a (sSup S / 2) := by
    intro x z hxz
    have hm : |a x - a z| ∈ S := Set.mem_insert_of_mem _ ⟨x,z,hxz,rfl⟩
    linarith [le_csSup hb hm]
  have hmid := midpoint_fits c a hp
  refine ⟨⟨⟨by dsimp [S] at *; linarith,_,hmid⟩,?_⟩,hmid⟩
  rintro e ⟨he,g,hg⟩
  have hh : sSup S ≤ 2*e := by
    apply csSup_le ⟨0,hz⟩
    rintro k (h | ⟨x,z,hxz,rfl⟩)
    · have : k=0 := h; linarith
    · exact pair_of_fits c a hg x z hxz
  change sSup S / 2 ≤ e
  linarith

theorem O3_infinite (hb : ¬BddAbove (deviations c a)) (e : ℝ) (he : 0 ≤ e) :
    ¬∃ g, fits c a e g := by
  rintro ⟨g,hg⟩
  apply hb
  refine ⟨2*e,?_⟩
  rintro k (h | ⟨x,z,hxz,rfl⟩)
  · have : k=0 := h; linarith
  · exact pair_of_fits c a hg x z hxz

theorem O2_vector {K : Type*} (A : X → K → ℝ) (e : ℝ) :
    (∃ g : Y → K → ℝ, ∀ x i, |A x i - g (c x) i| ≤ e) ↔
    ∀ i, pair c (fun x => A x i) e := by
  constructor
  · rintro ⟨g,h⟩ i
    exact pair_of_fits c _ (g := fun y => g y i) (fun x => h x i)
  · intro h
    exact ⟨fun y i => mid c (fun x => A x i) y, fun x i => midpoint_fits c _ (h i) x⟩

end MST.RealObservation
