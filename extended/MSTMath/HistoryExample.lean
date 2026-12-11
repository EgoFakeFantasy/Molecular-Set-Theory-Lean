import MSTMath.Snapshots

/-! Two two-event histories use the same boundary data and the same
timed event labels. All snapshots agree as sets of names; an internal
wire still distinguishes the histories. -/
namespace MST.HistoryExample
open MST.Ports MST.Wires MST.Ports.Frame
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

/-- Types 0,1,2 stand for E,S,P. Both events preserve port zero. -/
abbrev F : Frame (Fin 3) Unit ℕ where
  sig := ⟨fun _ => [0,1], fun _ => [0,2]⟩
  events := 2
  tag _ := ()
  atTime i := i.val + 1
  ins := [(0,0),(0,0),(1,0),(1,0)]
  outs := [(0,3),(0,3),(2,3),(2,3)]

def r : F.Retention where
  prev _ j := if j.val = 0 then some ⟨0, by exact Nat.zero_lt_succ _⟩ else none
  inj := by decide +kernel
  sameSort := by decide +kernel

abbrev Pin := Fin 4 ⊕ (Σ _ : Fin 2, Fin 2)

def route (same : Bool) : Pin → Pin
  | .inl i => if i=0 then .inr ⟨0,0⟩ else if i=1 then
          (if same then .inl 1 else .inr ⟨1,0⟩)
        else if i=2 then .inr ⟨0,1⟩ else .inr ⟨1,1⟩
  | .inr ⟨i,j⟩ => if j=1 then .inl (if i=0 then 2 else 3)
        else if i=0 then (if same then .inr ⟨1,0⟩ else .inl 0)
        else .inl (if same then 0 else 1)

def reverse (same : Bool) : Pin → Pin
  | .inl i => if i=0 then .inr ⟨if same then 1 else 0,0⟩
        else if i=1 then (if same then .inl 1 else .inr ⟨1,0⟩)
        else .inr ⟨if i=2 then 0 else 1,1⟩
  | .inr ⟨i,j⟩ => if j=1 then .inl (if i=0 then 2 else 3)
        else if i=0 then .inl 0 else if same then .inr ⟨0,0⟩ else .inl 1

def D (same : Bool) : F.Graph (· ≤ ·) where
  wire := ⟨route same, reverse same, by cases same <;> decide +kernel,
    by cases same <;> decide +kernel⟩
  species := by cases same <;> decide +kernel
  timed := by cases same <;> decide +kernel
  order := by cases same <;> decide +kernel

def name (same : Bool) : Pin → Fin 6
  | .inl i => ⟨i.val,by omega⟩
  | .inr ⟨i,j⟩ => if j=1 then (if i=0 then 4 else 5)
                  else if i=0 ∨ same then 0 else 1

def run (same : Bool) : Run (D same) r (Fin 6) where
  name := name same
  carry := by cases same <;> decide +kernel
  distinctBirths := by
    have h : ∀ s t : Pin, parent (D same) r s = none → parent (D same) r t = none →
          name same s = name same t → s=t := by cases same <;> decide +kernel
    exact fun s t e => Subtype.ext (h s t s.2 t.2 e)

def species (n : Fin 6) : Fin 3 := if n.val < 2 then 0 else if n.val < 4 then 1 else 2

theorem typed (same : Bool) : ∀ s, species ((run same).name s) = F.srcSort s := by
  cases same <;> decide +kernel

def raw (same : Bool) (t : ℕ) (n : Fin 6) : Prop :=
  ∃ s : F.Src, live (D same) t s ∧ (run same).name s = n

theorem as_snapshot (same : Bool) (t : ℕ) (n : (run same).Used) :
    raw same t n.val ↔ (run same).snapshot t n := Iff.rfl

instance (same : Bool) (t : ℕ) (n : Fin 6) : Decidable (raw same t n) := by
  unfold raw live; infer_instance

def names (t : ℕ) : List (Fin 6) :=
  if t=0 then [0,1,2,3] else if t=1 then [0,1,3,4] else if t≤3 then [0,1,4,5] else []

theorem raw_names (same : Bool) (t : ℕ) (n : Fin 6) : raw same t n ↔ n ∈ names t := by
  by_cases h : t < 4
  · have check : ∀ s : Bool, ∀ z : Fin 4, ∀ i, raw s z.val i ↔ i ∈ names z.val := by
      decide +kernel
    exact check same ⟨t,h⟩ n
  · have bd : ∀ j : F.Snk, F.snkTime j ≤ 3 := by decide +kernel
    simp only [names, if_neg (show t≠0 by omega),if_neg (show t≠1 by omega),
      if_neg (show ¬t≤3 by omega), List.not_mem_nil, iff_false]
    rintro ⟨u,⟨_,v⟩,_⟩
    specialize bd ((D same).wire.toFun u)
    omega

theorem identical_path (t : ℕ) (n : Fin 6) : raw true t n ↔ raw false t n :=
  (raw_names true t n).trans (raw_names false t n).symm

def counts (t : ℕ) : ℕ × ℕ × ℕ :=
  let m := (names t).map species
  (m.count 0,m.count 1,m.count 2)

theorem states_and_counts :
    (∀ t : Fin 4, (names t.val).Nodup) ∧ counts 0 = (2,2,0) ∧
    counts 1 = (2,1,1) ∧ counts 2 = (2,0,2) ∧ counts 3 = (2,0,2) := by
  decide +kernel

def web (same : Bool) : Web F.sig (· ≤ ·) F.ins F.outs where
  E := Fin 2
  finite := inferInstance
  label i := ((),i.val+1)
  net := {
    wire := ⟨route same,reverse same,(D same).wire.leftInv,(D same).wire.rightInv⟩
    species := by cases same <;> decide +kernel
    clock := by cases same <;> decide +kernel
    acyclic := by
      have lt : ∀ a b j k : Fin 2,
          route same (.inr ⟨a,j⟩) = .inr ⟨b,k⟩ → a<b := by
        cases same <;> decide +kernel
      intro a h
      have higher : ∀ x y, Relation.TransGen
          ((Interfaces.mk F.sig (fun i : Fin 2 => ((),i.val+1)) F.ins F.outs).Link
            ⟨route same,reverse same,(D same).wire.leftInv,(D same).wire.rightInv⟩) x y → x < y := by
        intro x y z
        induction z with
        | single e => obtain ⟨j,k,q⟩ := e; exact lt _ _ j k q
        | tail _ e ih => obtain ⟨j,k,q⟩ := e; exact lt_trans ih (lt _ _ j k q)
      exact lt_irrefl _ (higher a a h)
  }

theorem different :
    ¬ Nonempty (Web.Iso (web true) (web false)) := by
  rintro ⟨e⟩
  have k := e.wires (.inr ⟨(0:Fin 2),(0:Fin 2)⟩)
  have noEdge : ∀ a b j l : Fin 2,
      route false (.inr ⟨a,j⟩) ≠ .inr ⟨b,l⟩ := by decide +kernel
  exact noEdge (e.vertex (0:Fin 2)) (e.vertex (1:Fin 2)) 0 0 k

theorem distinct_arrows : (web true).toArrow ≠ (web false).toArrow :=
  fun h => different (Quotient.exact h)
end MST.HistoryExample
