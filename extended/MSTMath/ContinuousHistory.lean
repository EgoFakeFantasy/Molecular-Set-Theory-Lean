import MSTMath.HistoryExample
import MSTMath.Delays
/-! The same separation on a continuous clock, including the instants
of both events, the two boundaries and all times outside them. -/
noncomputable section
namespace MST.HistoryExample
open MST.Ports MST.Wires MST.Ports.Frame
set_option maxHeartbeats 900000

abbrev RF : Frame (Fin 3) Unit ℝ where
  sig := F.sig
  events := 2
  tag _ := ()
  atTime i := ((F.atTime i : ℕ) : ℝ)
  ins := F.ins.map fun v => (v.1, (v.2 : ℝ))
  outs := F.outs.map fun v => (v.1, (v.2 : ℝ))

theorem src_cast (s : Pin) : RF.srcTime s = (F.srcTime s : ℝ) := by
  rcases s with i|⟨i,j⟩
  · have h : ∀ u : Fin 4, u=0 ∨ u=1 ∨ u=2 ∨ u=3 := by decide
    rcases h i with rfl|rfl|rfl|rfl <;> rfl
  · rfl

theorem snk_cast (s : Pin) : RF.snkTime s = (F.snkTime s : ℝ) := by
  rcases s with i|⟨i,j⟩
  · have h : ∀ u : Fin 4, u=0 ∨ u=1 ∨ u=2 ∨ u=3 := by decide
    rcases h i with rfl|rfl|rfl|rfl <;> rfl
  · rfl

def dr (same : Bool) : RF.Graph (· ≤ ·) where
  wire := (D same).wire
  species := by cases same <;> decide +kernel
  timed s := by rw [src_cast,snk_cast]; exact Nat.cast_le.2 ((D same).timed s)
  order := by cases same <;> decide +kernel

def rr : RF.Retention where
  prev := r.prev
  inj := r.inj
  sameSort := r.sameSort

def runR (same : Bool) : Run (dr same) rr (Fin 6) where
  name := (run same).name
  carry := by cases same <;> decide +kernel
  distinctBirths := by
    have h : ∀ s t : Pin, parent (dr same) rr s = none → parent (dr same) rr t = none →
          name same s = name same t → s=t := by cases same <;> decide +kernel
    exact fun s t e => Subtype.ext (h s.val t.val s.2 t.2 e)

theorem typedR (same : Bool) : ∀ s, species ((runR same).name s) = RF.srcSort s := by
  cases same <;> decide +kernel

abbrev I := Interfaces.mk RF.sig (fun i : Fin 2 => ((),RF.atTime i)) RF.ins RF.outs

theorem inClock (s : Pin) : (I.label RF.ins RF.sig.outputs s).2 = RF.srcTime s := by
  rcases s with i|⟨a,b⟩ <;> rfl

theorem outClock (s : Pin) : (I.label RF.outs RF.sig.inputs s).2 = RF.snkTime s := by
  rcases s with i|⟨a,b⟩ <;> rfl

def webR (same : Bool) : Web RF.sig (· ≤ ·) RF.ins RF.outs where
  E := Fin 2
  finite := inferInstance
  label i := ((),RF.atTime i)
  net := {
    wire := (web same).net.wire
    species := by cases same <;> decide +kernel
    clock s := (inClock s).le.trans (((dr same).timed s).trans (outClock _).ge)
    acyclic := (web same).net.acyclic
  }

theorem real_distinct_arrows : (webR true).toArrow ≠ (webR false).toArrow := by
  intro h
  obtain ⟨e⟩ := Web.arrow_eq.1 h
  have k := e.wires (.inr ⟨(0:Fin 2),(0:Fin 2)⟩)
  have noEdge : ∀ a b j l : Fin 2,
      route false (.inr ⟨a,j⟩) ≠ .inr ⟨b,l⟩ := by decide +kernel
  exact noEdge (e.vertex (0:Fin 2)) (e.vertex (1:Fin 2)) 0 0 k

theorem cut {t : ℝ} (lo : 0≤t) (hi : t≤3) (same : Bool) (s : Pin) :
    live (dr same) t s ↔ live (D same) ⌊t⌋₊ s := by
  have equalAt : ∀ a : Pin, RF.readAt a = F.readAt a := by decide +kernel
  have endTime : ∀ a : Pin, F.readAt a = F.events+1 → F.snkTime a = 3 := by decide +kernel
  let z := route same s
  have iffE : t=(3:ℝ) ↔ ⌊t⌋₊ = 3 := by
    constructor
    · rintro rfl; norm_num
    · intro h
      have l := Nat.floor_le lo
      rw [h] at l; norm_num at l
      exact hi.antisymm l
  unfold live
  change RF.srcTime s ≤ t ∧ (t < RF.snkTime z ∨ t = RF.snkTime z ∧ RF.readAt z=F.events+1) ↔
    F.srcTime s ≤ ⌊t⌋₊ ∧ (⌊t⌋₊ < F.snkTime z ∨ ⌊t⌋₊ = F.snkTime z ∧ F.readAt z=F.events+1)
  rw [src_cast,snk_cast,equalAt,Nat.le_floor_iff lo,Nat.floor_lt lo]
  by_cases b : F.readAt z = F.events+1
  · rw [endTime z b]; norm_num [iffE]
  · simp [b]

def realRaw (same : Bool) (t : ℝ) (n : Fin 6) : Prop :=
  ∃ s : Pin, live (dr same) t s ∧ (runR same).name s=n

theorem real_snapshot (same : Bool) (t : ℝ) (n : (runR same).Used) :
    realRaw same t n.val ↔ (runR same).snapshot t n := Iff.rfl

theorem real_names (same : Bool) (t : ℝ) (n : Fin 6) :
    realRaw same t n ↔ 0≤t ∧ t≤3 ∧ n ∈ names ⌊t⌋₊ := by
  constructor
  · rintro ⟨s,v,a⟩
    have low : 0 ≤ t := by
      have l := v.1; rw [src_cast] at l
      exact (Nat.cast_nonneg _).trans l
    have high : t ≤ 3 := by
      have b : ∀ j : Pin, F.snkTime j ≤ 3 := by decide +kernel
      have l : t ≤ RF.snkTime ((dr same).wire.toFun s) :=
        v.2.elim (fun h => h.le) (fun h => h.1.le)
      rw [snk_cast] at l
      apply l.trans
      exact_mod_cast b _
    exact ⟨low,high,(raw_names same _ _).1 ⟨s,(cut low high same s).1 v,a⟩⟩
  · rintro ⟨l,h,k⟩
    obtain ⟨s,v,a⟩ := (raw_names same _ _).2 k
    exact ⟨s,(cut l h same s).2 v,a⟩

theorem real_identical_path (t : ℝ) (n : Fin 6) : realRaw true t n ↔ realRaw false t n :=
  (real_names true t n).trans (real_names false t n).symm

theorem real_wires (same : Bool) (s : Pin) :
    (webR same).net.wire s = (dr same).wire.toFun s := rfl

def realList (t : ℝ) : List (Fin 6) :=
  if 0≤t ∧ t≤3 then names ⌊t⌋₊ else []

theorem listing (same : Bool) (t : ℝ) :
    (realList t).Nodup ∧ ∀ n, n ∈ realList t ↔ realRaw same t n := by
  have nodup : ∀ k, (names k).Nodup := by
    intro k; unfold names; split_ifs <;> decide
  unfold realList
  split_ifs with h
  · exact ⟨nodup _,fun n => by rw [real_names]; exact ⟨fun k => ⟨h.1,h.2,k⟩,fun k => k.2.2⟩⟩
  · exact ⟨List.nodup_nil, fun n => by
      rw [real_names]; exact ⟨fun z => (by cases z),fun k => (h ⟨k.1,k.2.1⟩).elim⟩⟩

theorem real_counts (t : ℝ) (h : 0≤t) (k : t≤3) :
    let m := (realList t).map species
    (m.count 0,m.count 1,m.count 2) =
      if t<1 then (2,2,0) else if t<2 then (2,1,1) else (2,0,2) := by
  have h₁ : ⌊t⌋₊ < 1 ↔ t < 1 := by simp
  have h₂ : ⌊t⌋₊ < 2 ↔ t < 2 := by simpa using (Nat.floor_lt (n:=2) h)
  have h₃ : ⌊t⌋₊ ≤ 3 := by
    have t3 := (Nat.floor_le h).trans k
    exact_mod_cast t3
  simp only [realList,if_pos (And.intro h k),←h₁,←h₂]
  change counts ⌊t⌋₊ = _
  have p : ∀ j : Fin 4, counts j.val =
      if j.val<1 then (2,2,0) else if j.val<2 then (2,1,1) else (2,0,2) := by
    decide +kernel
  exact p ⟨_,Nat.lt_succ_of_le h₃⟩
end MST.HistoryExample
end
