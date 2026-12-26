import MSTMath.PopulationTheory

/-! A single designated state C, supplied by a common interpretation of
one free state parameter throughout. Its interpretation is not changed
from one sentence to the next. -/
namespace MST.PopulationTheory
open Kind FOL FOL.Formula
set_option maxHeartbeats 600000
variable {M : Model L}

def ctx : Nat → List Kind
  | 0 => [state]
  | n+1 => who :: ctx n

def which : {n : Nat} → Fin n → Var (ctx n) who
  | 0, i => nomatch i
  | n+1,i => Fin.cases .here (fun j => .there (which (n:=n) j)) i

def common : (n : Nat) → Var (ctx n) state
  | 0 => .here
  | n+1 => .there (common n)

def bind : (n : Nat) → Formula L (ctx n) → Formula L [state]
  | 0, f => f
  | n+1, f => bind n (ex who f)

def values (c : B M) : {n : Nat} → (Fin n → U M) → Assignment M (ctx n)
  | 0, _ => extend (empty M) c
  | n+1, f => extend (values c (n:=n) (fun i => f i.succ)) (f 0)

theorem at_common {n : Nat} (c : B M) (f : Fin n → U M) :
    values c f (common n)=c := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (fun i => f i.succ)

theorem at_which {n : Nat} (c : B M) (f : Fin n → U M) (i : Fin n) :
    values c f (which i)=f i := by
  induction n with
  | zero => exact nomatch i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih (fun i => f i.succ) j

theorem bind_iff (n : Nat) (c : B M) (f : Formula L (ctx n)) :
    holds M (extend (empty M) c) (bind n f) ↔
    ∃ x : Fin n → U M, holds M (values c x) f := by
  induction n with
  | zero => exact ⟨fun h => ⟨Fin.elim0,h⟩,fun ⟨_,h⟩ => h⟩
  | succ n ih =>
    rw [bind,ih]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨u,hu⟩ := (holds_ex ..).1 h
      exact ⟨Fin.cases (motive:=fun _ : Fin (n+1) => U M) u x,hu⟩
    · rintro ⟨x,h⟩
      exact ⟨fun i => x i.succ,(holds_ex ..).2 ⟨x 0,h⟩⟩

def neq {n : Nat} (i j : Fin n) : Formula L (ctx n) :=
  if i=j then .imp .bot .bot else
    (Formula.eq (s:=who) (.var (which i)) (.var (which j))).neg

def threshold (n : Nat) :=
  bind n (both
    (conj ((List.finRange n).flatMap (fun i => (List.finRange n).map (neq i))))
    (conj ((List.finRange n).map (fun i => member (.var (which i)) (.var (common n))))))

abbrev accepts (c : B M) (f : Formula L [state]) :=
  holds M (extend (empty M) c) f

theorem threshold_iff (c : B M) (n : Nat) :
    accepts c (threshold n) ↔ CapacityAudit.Size {i | has M i c} n := by
  unfold accepts threshold CapacityAudit.Size
  rw [bind_iff]
  apply exists_congr; intro f
  have ne (i j : Fin n) : holds M (values c f) (neq i j) ↔ (f i = f j → i=j) := by
    by_cases h : i=j
    · subst j; simp [neq,holds]
    · simp [neq,holds,at_which,term,h]
  simp only [both,holds_conj,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  simp only [List.forall_mem_flatMap,List.forall_mem_map,List.mem_finRange,
    forall_const,ne,eval_mem,term,at_which,at_common,Set.mem_ofPred]
  rfl

def PopulationFinite (c : B M) := Finite {x // has M x c}

theorem every_finite_part (l : List Nat) :
    ∃ (n : Nat) (c : B (canon n)), holds (canon n) (empty _) (theory n) ∧
      PopulationFinite c ∧ ∀ k ∈ l, accepts c (threshold k) := by
  obtain ⟨n,_,h⟩ := CapacityAudit.size_finite l
  let c : B (canon n) := fun _ => true
  refine ⟨n,c,canon_models n,?_,?_⟩
  · letI : Finite (U (canon n)) := inferInstanceAs (Finite (Fin n))
    unfold PopulationFinite; infer_instance
  · intro k hk
    obtain ⟨f,u,_⟩ := h k hk
    exact (threshold_iff ..).2 ⟨f,u,fun _ => rfl⟩

theorem no_finite_state (c : B M) (h : PopulationFinite c) :
    ¬ ∀ k, accepts c (threshold k) := by
  intro all
  let I := {x // has M x c}
  letI : Finite I := h
  letI := Fintype.ofFinite I
  obtain ⟨f,u,v⟩ := (threshold_iff ..).1 (all (Fintype.card I+1))
  let g : Fin (Fintype.card I+1) → I := fun i => ⟨f i,v i⟩
  have b := Fintype.card_le_of_injective g (fun _ _ e => u (congrArg Subtype.val e))
  rw [Fintype.card_fin] at b
  exact Nat.not_succ_le_self _ b

def infinite : Model L where
  value t := match t with
    | who => Nat
    | state => Nat → Bool
  fn := by
    intro f
    cases f with
    | zero => exact fun _ _ => false
    | sing => exact fun a i => decide (i = a (0 : Fin 1))
    | join => exact fun a i => a (0 : Fin 2) i || a (1 : Fin 2) i
  pred := fun _ a => a (1 : Fin 2) (a (0 : Fin 2))

theorem holds_infinite :
    holds infinite (empty _) core ∧
    ∃ c : B infinite, ∀ k, accepts c (threshold k) := by
  rw [core_iff]
  refine ⟨⟨?_,?_,?_,?_⟩,fun _ => true,?_⟩
  · intro a b e
    change ∀ i : Nat, a i = true ↔ b i = true at e
    exact funext (fun i => Bool.eq_iff_iff.mpr (e i))
  · intro _; exact Bool.false_ne_true
  · change ∀ x y : Nat, decide (y=x) = true ↔ y=x
    exact fun _ _ => decide_eq_true_iff
  · intro a b i; exact Iff.of_eq (Bool.or_eq_true (a i) (b i))
  · intro k; exact (threshold_iff ..).2 ⟨Fin.val,Fin.val_injective,fun _ => rfl⟩

/-- A refutation calculus for arbitrary premise sets fails at least one of
soundness, finite support, or completeness on the finite-parameter class. -/
theorem impossibility
    (refutes : (Formula L [state] → Prop) → Prop)
    (soundness : ∀ G, refutes G → ∀ N : Model L, holds N (empty _) core →
      ∀ c : B N, PopulationFinite c → (∀ q, G q → accepts c q) → False)
    (support : ∀ G, refutes G → ∃ qs : List (Formula L [state]),
      (∀ q ∈ qs, G q) ∧ refutes (fun q => q ∈ qs))
    (complete : ∀ G, (∀ N : Model L, holds N (empty _) core →
      ∀ c : B N, PopulationFinite c → ¬ ∀ q, G q → accepts c q) → refutes G) : False := by
  classical
  have all := complete (fun q => q ∈ Set.range threshold) (by
    intro N _ c h m; exact no_finite_state c h (fun n => m _ ⟨n,rfl⟩))
  obtain ⟨qs,sub,j⟩ := support _ all
  have extract : ∀ l : List (Formula L [state]), (∀ q ∈ l, q ∈ Set.range threshold) →
      ∃ ks : List Nat, ∀ q ∈ l, ∃ k ∈ ks, threshold k = q := by
    intro l; induction l with
    | nil => exact fun _ => ⟨[],by simp⟩
    | cons a l ih =>
      intro g
      obtain ⟨k,hk⟩ := g a (List.mem_cons_self ..)
      obtain ⟨ks,h⟩ := ih (fun q hq => g _ (List.mem_cons_of_mem _ hq))
      refine ⟨k::ks,?_⟩
      intro q hq
      rcases List.mem_cons.1 hq with rfl|hq
      · exact ⟨k,List.mem_cons_self ..,hk⟩
      · obtain ⟨i,hi,a⟩ := h q hq; exact ⟨i,List.mem_cons_of_mem _ hi,a⟩
  obtain ⟨ks,h⟩ := extract qs sub
  obtain ⟨n,c,k,s,m⟩ := every_finite_part ks
  apply soundness _ j (canon n) ((theory_iff ..).1 k).1 c s
  intro q hq; obtain ⟨i,hi,rfl⟩ := h q hq; exact m i hi
end MST.PopulationTheory
