import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

namespace MST.Delays
/-- A finite topological numbering: previous endpoints are strictly smaller.
An implicit zero-length source edge enters every numbered vertex (including the sink). -/
abbrev Edges := (v : Nat) → Finset (Fin v × ℝ)

noncomputable def lengths (E : Edges) (v : Nat) : Finset ℝ := by
  classical
  exact insert 0 ((E v).biUnion (fun e => (lengths E e.1).image (fun z => z + e.2)))
termination_by v
decreasing_by exact e.1.isLt

theorem zero_length (E : Edges) (v : Nat) : 0 ∈ lengths E v := by
  classical
  rw [lengths]
  exact Finset.mem_insert_self _ _
noncomputable def longest (E : Edges) (v : Nat) := (lengths E v).max' ⟨0,zero_length E v⟩
theorem nonneg (E : Edges) (v : Nat) : 0 ≤ longest E v :=
  Finset.le_max' _ _ (zero_length E v)
theorem edge (E : Edges) (v : Nat) (e : Fin v × ℝ) (he : e ∈ E v) :
    longest E e.1 + e.2 ≤ longest E v := by
  classical
  apply Finset.le_max'
  rw [lengths.eq_1 E v]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨e,he,Finset.mem_image.mpr ⟨_,Finset.max'_mem _ _,rfl⟩⟩)

def feasible (E : Edges) (sink : Nat) (T : ℝ) (t : Nat → ℝ) : Prop :=
  t sink = T ∧ (∀ v ≤ sink, 0 ≤ t v) ∧
  ∀ v ≤ sink, ∀ e ∈ E v, t e.1 + e.2 ≤ t v

theorem path_lower (E : Edges) {s T t} (ht : feasible E s T t) (v : Nat) (hv : v ≤ s) :
    ∀ d ∈ lengths E v, d ≤ t v := by
  classical
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro d hd
    rw [lengths] at hd
    rcases Finset.mem_insert.mp hd with rfl | hm
    · exact ht.2.1 _ hv
    · obtain ⟨e,he,hh⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨u,hu,huval⟩ := Finset.mem_image.mp hh
      have hl := ih _ e.1.isLt (e.1.isLt.le.trans hv) u hu
      have hr := ht.2.2 _ hv e he
      change u + e.2 = d at huval
      linarith

theorem minimal (E : Edges) {s T t} (ht : feasible E s T t) {v} (hv : v ≤ s) :
    longest E v ≤ t v := path_lower E ht _ hv _ (Finset.max'_mem _ _)

/-- The endpoint may be later than its earliest time. -/
theorem T4 (E : Edges) (s : Nat) (T : ℝ) :
    (∃ t, feasible E s T t) ↔ longest E s ≤ T := by
  constructor
  · rintro ⟨t,ht⟩
    exact (minimal E ht le_rfl).trans_eq ht.1
  · intro hT
    let t (i : Nat) := if i=s then T else longest E i
    refine ⟨t,by simp [t],?_,?_⟩
    · intro v _
      by_cases h : v=s
      · simpa [t,h] using (nonneg E s).trans hT
      · simpa [t,h] using nonneg E v
    · intro v hv e he
      have hh : (e.1.val : Nat) ≠ s := by have := e.1.isLt; omega
      by_cases h : v=s
      · subst v; simpa [t,hh] using (edge E s e he).trans hT
      · simpa [t,hh,h] using edge E v e he

/-- The zero-delay sink edge from each event supplies the upper endpoint bound. -/
theorem endpoint_range (E : Edges) {s T t} (ht : feasible E s T t)
    (bridge : ∀ i : Fin s, (i,0) ∈ E s) (i : Fin s) : 0 ≤ t i ∧ t i ≤ T := by
  refine ⟨ht.2.1 i i.isLt.le,?_⟩
  simpa [ht.1] using ht.2.2 s le_rfl (i,0) (bridge i)

end MST.Delays
