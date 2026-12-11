import MSTMath.Journal
import MSTMath.RealObservation
import MSTMath.FiniteCapacity
import MSTMath.GraphUniversal
import MST.TableSemantics

/-! Snapshots of one finite name-bearing history, and the ordinary
state action induced by arbitrary auxiliary finite tables. -/
noncomputable section
namespace MST.Ports.Frame
universe u
variable {A R T : Type u} [LinearOrder T] {F : Frame A R T}
variable (D : F.Graph (· ≤ ·)) (r : F.Retention)

/-- After all events at time t. An output wire is still visible at its
boundary time; an event consuming at precisely t has already fired. -/
def live (t : T) (s : F.Src) : Prop :=
  F.srcTime s ≤ t ∧ (t < F.snkTime (D.wire.toFun s) ∨
    t = F.snkTime (D.wire.toFun s) ∧ F.readAt (D.wire.toFun s) = F.events+1)

theorem live_excludes {t : T} {s z : F.Src}
    (hs : live D t s) (hz : live D t z) (q : (lines D r).Before s z) : False := by
  have k := before_separates D r q
  rcases hs.2 with h|⟨_,h⟩
  · exact (not_lt_of_ge (k.2.trans hz.1)) h
  · have b : F.born z ≤ F.events := by
      rcases z with i|⟨i,j⟩
      · exact Nat.zero_le _
      · exact i.isLt
    exact Nat.not_succ_le_self F.events (h.ge.trans (k.1.trans b))

namespace Run
variable {D r} {N : Type u} (a : Run D r N)
theorem name_live_unique {t : T} {s z : F.Src}
    (hs : live D t s) (hz : live D t z) (same : a.name s = a.name z) : s=z := by
  rcases (lines D r).same_origin (a.roots_of_equal same) with e|k|k
  · exact e
  · exact (live_excludes D r hs hz k).elim
  · exact (live_excludes D r hz hs k).elim

abbrev Used := Set.range a.name

@[instance_reducible] def actualTable : Fintype a.Used := by
  classical
  exact Fintype.ofEquiv (Origins D r) a.names

def capacity : Population.Capacity a.Used (letI := a.actualTable; Fintype.card a.Used) := by
  letI := a.actualTable
  exact ⟨Finset.univ.toList,Finset.nodup_toList _,by simp,fun _ => by simp⟩

def populations := Population.model a.Used

theorem representation {X : Type*} (p : Population a.Used X) :
    Nonempty (Iso X (a.Used → Prop)) := ⟨p.M1 a.capacity⟩

def snapshot (t : T) (n : a.Used) := ∃ s, live D t s ∧ a.name s = n.val
def encode (t : T) : Selector a.Used := Selector.encode (a.snapshot t)

theorem snapshot_selector (t : T) (n : a.Used) :
    (a.encode t).run (some n) = some n ↔ a.snapshot t n := by
  change Selector.decode (Selector.encode (a.snapshot t)) n ↔ _
  rw [Selector.decode_encode]

theorem exact_witness (t : T) (n : a.Used) :
    a.snapshot t n ↔ ∃! s, live D t s ∧ a.name s = n.val := by
  constructor
  · rintro ⟨s,l,k⟩
    exact ⟨s,⟨l,k⟩, fun z hz => a.name_live_unique hz.1 l (hz.2.trans k.symm)⟩
  · exact ExistsUnique.exists

theorem respects_renaming {N' : Type u} (b : Run D r N') (t : T) (s : F.Src) :
    a.snapshot t ⟨a.name s,s,rfl⟩ ↔ b.snapshot t (a.rename b ⟨a.name s,s,rfl⟩) := by
  rw [a.rename_at b]
  have iff (x y : F.Src) : a.name x = a.name y ↔ b.name x = b.name y := by
    constructor
    · intro h
      have e := a.roots_of_equal h
      exact (b.at_origin x).trans ((congrArg b.name e).trans (b.at_origin y).symm)
    · intro h
      have e := b.roots_of_equal h
      exact (a.at_origin x).trans ((congrArg a.name e).trans (a.at_origin y).symm)
  exact exists_congr fun _ => and_congr_right fun _ => iff _ _

def weight (w : a.Used → ℝ) (p : a.Used → Prop) : ℝ := by
  classical
  letI := a.actualTable
  exact ∑ n, if p n then w n else 0

theorem selector_weight (w : a.Used → ℝ) (t : T) :
    a.weight w (Selector.decode (a.encode t)) = a.weight w (a.snapshot t) := by
  simp [encode]

theorem observation_descent {Y : Type*} (w : a.Used → ℝ)
    (X : Set (a.Used → Prop)) (c : X → Y) (e : ℝ) :
    let α := fun p : X => a.weight w p.val
    ((∃ g : Y → ℝ, α = g ∘ c) ↔ Observation.ConstantOnFibres c α) ∧
    ((∃ g : Y → ℝ, RealObservation.fits c α e g) ↔ RealObservation.pair c α e) :=
  ⟨Observation.O1 _ _ 0,RealObservation.O2 _ _ _⟩
end Run
end MST.Ports.Frame
end
