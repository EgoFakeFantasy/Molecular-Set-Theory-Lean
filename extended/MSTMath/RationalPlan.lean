import MSTMath.Elimination

/-! Exact column closure. Every round tries all one-letter extensions of
the preceding frozen basis. The tags are the actual word and readout. -/
namespace MST.Plan
open Matrix Module Submodule Elim
variable {S I J : Type*} [Fintype S]
variable (P : I → Matrix S S ℚ) (o : J → S → ℚ)

abbrev Tag (I J : Type*) := Option (List I × J)
abbrev Table (S I J : Type*) := Elim.System S (Tag I J)
local notation "F" => (fun i => Matrix.mulVecLin (P i))
def value : Tag I J → S → ℚ
 | none => 1
 | some (w,j) => Control.col F o w j

def seed (s₀ : S) : Table S I J where
  dim := 1
  tag _ := none
  coeff _ := LinearMap.proj s₀

def prepend (i : I) : Tag I J → Tag I J
  | none => none
  | some (w,j) => some (i::w,j)

variable (s₀ : S) (slots : List S) (letters : List I) (reads : List J)
def initial := scan (value P o) (seed s₀) slots (reads.map fun j => some ([],j))
def successors (B : Table S I J) :=
  letters.flatMap fun i => (List.finRange B.dim).map fun k => prepend i (B.tag k)
def stage : Nat → Table S I J
 | 0 => initial P o s₀ slots reads
 | k+1 =>
   let B := stage k
   scan (value P o) B slots (successors letters B)
def depth := Fintype.card S - (initial P o s₀ slots reads).dim
def solve := stage P o s₀ slots letters reads (depth P o s₀ slots reads)

def width : Tag I J → Nat
  | none => 0
  | some (w,_) => w.length

local notation "ν" => value P o
local notation "atN" => stage P o s₀ slots letters reads
local notation "init" => initial P o s₀ slots reads
local notation "sol" => solve P o s₀ slots letters reads

theorem good (k : Nat) : dual ν (atN k) := by
  induction k with
  | zero =>
    apply scan_dual
    intro i j
    have h : i = j := Subsingleton.elim (α:=Fin 1) i j
    rw [ite_eq_left h]; rfl
  | succ k ih => exact scan_dual _ _ _ ih _

theorem first (k : Nat) : keptFirst (atN k) none := by
  induction k with
  | zero => exact scan_first _ _ _ ⟨Nat.zero_lt_succ 0,rfl⟩ _
  | succ k ih => exact scan_first _ _ _ ih _

theorem short (k : Nat) : ∀ i, width ((atN k).tag i) ≤ k := by
  induction k with
  | zero =>
    apply scan_tags _ _ _ _ (fun t => width t ≤ 0)
    · intro _; exact le_rfl
    · intro t ht
      obtain ⟨j,_,rfl⟩ := List.mem_map.1 ht
      exact le_rfl
  | succ k ih =>
    rw [stage]
    apply scan_tags _ _ _ _ (fun t => width t ≤ k+1)
    · intro i; exact Nat.le.step (ih i)
    · intro t ht
      obtain ⟨i,_,m⟩ := List.mem_flatMap.1 ht
      obtain ⟨j,_,rfl⟩ := List.mem_map.1 m
      have h := ih j
      cases e : (atN k).tag j with
      | none => exact Nat.zero_le _
      | some w => rw [e] at h; exact Nat.succ_le_succ h

variable (hu : ∀ i, P i *ᵥ 1 = 1)
variable (allS : ∀ s, s ∈ slots) (allI : ∀ i, i ∈ letters) (allJ : ∀ j, j ∈ reads)

include allS allJ in
theorem initial_space : space ν init = Control.W F o 1 0 := by
  have sub (Z : Submodule ℚ (S → ℚ)) : space ν init ≤ Z ↔ (1 : S → ℚ) ∈ Z ∧ ∀ j, o j ∈ Z := by
    rw [initial,scan_le _ _ _ allS,fits]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨h _ (Set.mem_range_self (0:Fin 1)),fun j => h' _ (List.mem_map.2 ⟨j,allJ j,rfl⟩)⟩
    · rintro ⟨h,h'⟩
      refine ⟨?_,?_⟩
      · rintro _ ⟨i,rfl⟩; exact h
      · intro t ht; obtain ⟨j,_,rfl⟩ := List.mem_map.1 ht; exact h' _
  apply le_antisymm
  · exact (sub _).2 ⟨subset_span (Or.inl rfl : (1:S→ℚ) ∈ Control.generators F o 1 0),
      fun j => subset_span (Or.inr ⟨[],j,le_rfl,rfl⟩ : o j ∈ Control.generators F o 1 0)⟩
  · apply span_le.2
    have h := (sub _).1 le_rfl
    rintro x (rfl|⟨w,j,l,rfl⟩)
    · exact h.1
    · have eq : w=[] := List.length_eq_zero_iff.1 (by omega)
      subst w; exact h.2 _

include hu in
theorem value_prefix (i : I) (t : Tag I J) : ν (prepend i t) = F i (ν t) := by
  cases t with
  | none => exact (hu i).symm
  | some w => rfl

include hu allS allI in
theorem grow_space (B : Table S I J) :
    space ν (scan ν B slots (successors letters B)) =
      Control.grow F (space ν B) := by
  apply le_antisymm
  · rw [scan_le _ _ _ allS]
    refine ⟨le_sup_left,?_⟩
    intro x hx
    obtain ⟨i,_,m⟩ := List.mem_flatMap.1 hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.1 m
    have hi : (space ν B).map (F i) ≤ Control.grow F (space ν B) :=
      (le_iSup (fun k => (space ν B).map (F k)) i).trans le_sup_right
    exact hi ⟨_,subset_span (Set.mem_range_self j),(value_prefix P o hu i _).symm⟩
  · have pay := (scan_le ν B slots allS (successors letters B)
      (space ν (scan ν B slots (successors letters B)))).1 le_rfl
    apply sup_le pay.1
    apply iSup_le
    intro i
    apply map_le_iff_le_comap.2
    apply span_le.2
    rintro _ ⟨j,rfl⟩
    change F i (ν (B.tag j)) ∈ space ν (scan ν B slots (successors letters B))
    rw [←value_prefix P o hu]
    exact pay.2 _ (List.mem_flatMap.2 ⟨i,allI i,List.mem_map.2 ⟨j,by simp,rfl⟩⟩)

include hu allS allI allJ in
theorem stage_space (k : ℕ) : space ν (atN k) = Control.W F o 1 k := by
  induction k with
  | zero => exact initial_space P o s₀ slots reads allS allJ
  | succ k ih =>
    rw [stage,grow_space P o slots letters hu allS allI,ih,Control.W_succ _ _ _ hu]

include allS allJ in
theorem depth_eq : depth P o s₀ slots reads = Control.Bound F o 1 := by
  have h : dual ν init := good P o s₀ slots [] reads 0
  rw [depth,←dim_rank ν init h,initial_space P o s₀ slots reads allS allJ,Control.Bound,
    Module.finrank_pi]

def tableau (B : Table S I J) := Matrix.of fun s i => ν (B.tag i) s

include hu allS allI allJ in
theorem exact_solution :
    Control.IsColumnBasis P o (tableau P o sol) ∧
    keptFirst sol none ∧ ∀ k, width ((sol).tag k) ≤ Control.Bound F o 1 := by
  refine ⟨⟨independent ν sol (good P o s₀ slots letters reads _),?_⟩,
    first P o s₀ slots letters reads _,?_⟩
  · change space ν sol = _
    rw [solve,stage_space P o s₀ slots letters reads hu allS allI allJ,
      depth_eq P o s₀ slots reads allS allJ]
    exact (Control.P1 F o 1 hu).symm
  · rw [←depth_eq P o s₀ slots reads allS allJ]
    exact short _ _ _ _ _ _ _
end MST.Plan
