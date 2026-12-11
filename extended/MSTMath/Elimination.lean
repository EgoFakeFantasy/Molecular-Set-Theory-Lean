import MSTMath.RationalControl
namespace MST.Elim
open Submodule Module
variable {S F : Type*}

structure System (S F : Type*) where
  dim : Nat
  tag : Fin dim → F
  coeff : Fin dim → (S → ℚ) →ₗ[ℚ] ℚ
variable (v : F → S → ℚ) (B : System S F)
abbrev col (i : Fin B.dim) := v (B.tag i)
def dual := ∀ i j : Fin B.dim, B.coeff i (col v B j) = if i = j then 1 else 0
def space : Submodule ℚ (S → ℚ) := span ℚ (Set.range (col v B))

def residual (s : S) : (S → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj s - ∑ i : Fin B.dim, (col v B i s) • B.coeff i
def nextDual (x : F) (s : S) : (S → ℚ) →ₗ[ℚ] ℚ :=
   (residual v B s (v x))⁻¹ • residual v B s

def more (x : F) (s : S) : System S F where
  dim := B.dim + 1
  tag := Fin.snoc B.tag x
  coeff := Fin.snoc (fun i => B.coeff i - B.coeff i (v x) • nextDual v B x s) (nextDual v B x s)

def add (slots : List S) (x : F) : System S F :=
  match slots.find? (fun s => decide (residual v B s (v x) ≠ 0)) with
  | none => B
  | some s => more v B x s

theorem residual_eq (s : S) (y : S → ℚ) :
    residual v B s y = y s - (∑ i, B.coeff i y • col v B i) s := by
  simp [residual,LinearMap.sum_apply,Finset.sum_apply,mul_comm]

theorem extract (ok : dual v B) (c : Fin B.dim → ℚ) (i : Fin B.dim) :
    B.coeff i (∑ j, c j • col v B j) = c i := by
  simp [map_sum,ok i]

theorem independent (ok : dual v B) : LinearIndependent ℚ (col v B) := by
  apply Fintype.linearIndependent_iff.2
  intro c e i
  rw [←extract v B ok c i,e,map_zero]

theorem dim_rank (ok : dual v B) : finrank ℚ (space v B) = B.dim := by
  rw [space,finrank_span_eq_card (independent v B ok),Fintype.card_fin]

theorem residual_on (ok : dual v B) (s : S) (j : Fin B.dim) :
    residual v B s (col v B j) = 0 := by
  simp [residual_eq,fun i => ok i j,ite_smul,ite_apply]

theorem reconstruct (ok : dual v B) {y : S → ℚ} (mem : y ∈ space v B) :
    ∑ i, B.coeff i y • col v B i = y := by
  funext s
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [←residual_eq]
  have le : space v B ≤ LinearMap.ker (residual v B s) := by
    apply span_le.2; rintro _ ⟨i,rfl⟩; exact residual_on v B ok s i
  exact le mem

theorem more_dual (ok : dual v B) (x : F) (s : S)
    (pivot : residual v B s (v x) ≠ 0) : dual v (more v B x s) := by
  have old (j : Fin B.dim) : nextDual v B x s (col v B j) = 0 := by
    simp [nextDual,residual_on v B ok]
  have one : nextDual v B x s (v x) = 1 := by simp [nextDual,pivot]
  change ∀ i j : Fin (B.dim+1), (more v B x s).coeff i (col v (more v B x s) j) = _
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [more,col,Fin.snoc_last,Fin.snoc_castSucc,one,show ∀ j, nextDual v B x s (v (B.tag j)) = 0 from old,
      fun i : Fin B.dim => (Fin.castSucc_ne_last i).symm,
      show ∀ i j, B.coeff i (v (B.tag j)) = if i=j then 1 else 0 from ok]

theorem more_range (x : F) (s : S) :
    Set.range (more v B x s).tag = insert x (Set.range B.tag) := by
  ext z; constructor
  · rintro ⟨i,rfl⟩
    change (more v B x s).tag (show Fin (B.dim + 1) from i) ∈ insert x (Set.range B.tag)
    induction i using Fin.lastCases with
    | last => simp [more]
    | cast j => exact Or.inr ⟨j,by simp [more]⟩
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨Fin.last _,by simp [more]⟩
    · exact ⟨i.castSucc,by simp [more]⟩

variable (slots : List S)

theorem add_dual (ok : dual v B) (x : F) : dual v (add v B slots x) := by
  unfold add; split
  · exact ok
  · rename_i s h
    have p := List.find?_some h
    exact more_dual v B ok _ _ (of_decide_eq_true p)

theorem fits (Z : Submodule ℚ (S → ℚ)) :
    space v B ≤ Z ↔ ∀ t ∈ Set.range B.tag, v t ∈ Z := by
  rw [space,span_le]
  constructor
  · rintro h _ ⟨i,rfl⟩; exact h (Set.mem_range_self i)
  · rintro h _ ⟨i,rfl⟩; exact h _ (Set.mem_range_self i)

theorem add_le (all : ∀ s, s ∈ slots) (x : F) (Z : Submodule ℚ (S → ℚ)) :
    space v (add v B slots x) ≤ Z ↔ space v B ≤ Z ∧ v x ∈ Z := by
  unfold add; split
  · rename_i h
    have eq : v x = ∑ i, B.coeff i (v x) • col v B i := by
      funext s
      apply sub_eq_zero.mp; rw [←residual_eq]
      simpa using List.find?_eq_none.mp h s (all s)
    constructor
    · intro hZ
      refine ⟨hZ,?_⟩; rw [eq]
      exact Z.sum_mem fun i _ => Z.smul_mem _ (hZ (subset_span (Set.mem_range_self i)))
    · exact And.left
  · rw [fits,more_range,fits]
    simp [and_comm]

def keptFirst (x : F) := ∃ p : 0 < B.dim, B.tag ⟨0,p⟩ = x

theorem add_first {t : F} (h : keptFirst B t) (x : F) :
    keptFirst (add v B slots x) t := by
  unfold add; split
  · exact h
  · rename_i s _
    obtain ⟨p,e⟩ := h
    refine ⟨Nat.zero_lt_succ _,?_⟩
    change (more v B x s).tag (⟨0,p⟩ : Fin B.dim).castSucc = t
    simp only [more,Fin.snoc_castSucc,e]

def scan (L : List F) : System S F := L.foldl (fun T x => add v T slots x) B

theorem scan_dual (ok : dual v B) (L : List F) : dual v (scan v B slots L) := by
  induction L generalizing B with
  | nil => exact ok
  | cons _ _ ih => exact ih _ (add_dual v B slots ok _)

theorem scan_le (all : ∀ s, s ∈ slots) (L : List F) (Z : Submodule ℚ (S → ℚ)) :
    space v (scan v B slots L) ≤ Z ↔ space v B ≤ Z ∧ ∀ t ∈ L, v t ∈ Z := by
  induction L generalizing B with
  | nil => simp [scan]
  | cons x L ih =>
    change space v (scan v (add v B slots x) slots L) ≤ Z ↔ _
    rw [ih, add_le v B slots all]
    simp [and_assoc]

theorem scan_first {t : F} (h : keptFirst B t) (L : List F) :
    keptFirst (scan v B slots L) t := by
  induction L generalizing B with
  | nil => exact h
  | cons _ _ ih => exact ih _ (add_first v B slots h _)

theorem scan_tags (L : List F) (Q : F → Prop)
    (init : ∀ i, Q (B.tag i)) (fresh : ∀ t ∈ L, Q t) :
    ∀ i, Q ((scan v B slots L).tag i) := by
  induction L generalizing B with
  | nil => exact init
  | cons x L ih =>
    apply ih (add v B slots x) _ (fun t h => fresh _ (List.mem_cons_of_mem _ h))
    unfold add; split
    · exact init
    · rename_i s _
      intro i
      have h : (more v B x s).tag i ∈ insert x (Set.range B.tag) := by
        rw [←more_range v B x s]; exact Set.mem_range_self _
      rcases h with hx|⟨j,hj⟩
      · rw [hx]; exact fresh _ (by simp)
      · rw [←hj]; exact init _

end MST.Elim
