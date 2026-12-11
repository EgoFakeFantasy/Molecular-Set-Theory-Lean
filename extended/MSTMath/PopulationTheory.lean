import MSTMath.FiniteCapacity

/-! From the four population laws and a genuine first-order size sentence
to the typed finite-diagram decision and proof procedure. Neither a
powerset assumption on arbitrary models nor a nonempty individual sort
is required. -/
namespace MST.PopulationTheory
open FOL FOL.Formula
set_option maxHeartbeats 800000

inductive Kind | who | state deriving DecidableEq
inductive Op | zero | sing | join deriving DecidableEq
open Kind

abbrev L : Language where
  sort := Kind
  fn := Op
  pred := Unit
  fnAr f := match f with | .zero => 0 | .sing => 1 | .join => 2
  fnArg f _ := match f with | .sing => who | _ => state
  fnOut _ := state
  predAr _ := 2
  predArg _ := Fin.cases who (fun _ => state)

def alphabet : Alphabet L where
  sorts := [who,state]
  fns := [.zero,.sing,.join]
  preds := [()]
  sortAll s := by cases s <;> simp
  fnAll f := by cases f <;> simp
  predAll p := by cases p; simp
  sortEq := inferInstanceAs (DecidableEq Kind)

variable {C : List Kind}
def zero : Term L C state := Term.fn (L:=L) Op.zero (fun i => nomatch i)
def sing (x : Term L C who) : Term L C state := Term.fn (L:=L) Op.sing (fun _ => x)
def join (s t : Term L C state) : Term L C state :=
  Term.fn (L:=L) Op.join (Fin.cases s (fun _ => t))
def member (x : Term L C who) (s : Term L C state) : Formula L C :=
  .rel () (Fin.cases x (fun _ => s))

def both (p q : Formula L C) := conj [p,q]
def bic (p q : Formula L C) := both (p.imp q) (q.imp p)

abbrev Sentence := Formula L []

def F0 : Sentence :=
  .all state (.all state (.imp
    (.all who (bic (member (.var .here) (.var (.there (.there .here))))
      (member (.var .here) (.var (.there .here)))))
    (Formula.eq (s:=state) (.var (.there .here)) (.var .here))))
def F1 : Sentence := .all who (member (.var .here) zero).neg
def F2 : Sentence :=
  .all who (.all who (bic (member (.var .here) (sing (.var (.there .here))))
    (.eq (s:=who) (.var .here) (.var (.there .here)))))
def F3 : Sentence :=
  .all state (.all state (.all who
    (bic (member (.var .here) (join (.var (.there (.there .here))) (.var (.there .here))))
      (disj [member (.var .here) (.var (.there (.there .here))),
             member (.var .here) (.var (.there .here))]))))

def core := conj [F0,F1,F2,F3]

variable (M : Model L)
abbrev U := M.value who
abbrev B := M.value state
def z : B M := M.fn .zero (fun i => nomatch i)
def s (x : U M) := M.fn .sing (fun _ => x)
def j (a b : B M) := M.fn .join (Fin.cases a (fun _ => b))
def has (x : U M) (a : B M) : Prop := M.pred () (Fin.cases x (fun _ => a)) = true

variable (ρ : Assignment M C)
@[simp] theorem eval_zero : term M ρ zero = z M := by
  unfold zero z; rw [term]; congr 1; funext i; exact nomatch i
@[simp] theorem eval_sing (x : Term L C who) : term M ρ (sing x) = s M (term M ρ x) := rfl
@[simp] theorem eval_join (a b : Term L C state) :
    term M ρ (join a b) = j M (term M ρ a) (term M ρ b) := by
  unfold join j; rw [term]; congr 1; funext i; cases i using Fin.cases <;> rfl
@[simp] theorem eval_mem (x : Term L C who) (a : Term L C state) :
    holds M ρ (member x a) ↔ has M (term M ρ x) (term M ρ a) := by
  unfold member has; rw [holds]; apply iff_of_eq; congr 2
  funext i; cases i using Fin.cases <;> rfl
@[simp] theorem eval_bic (p q : Formula L C) :
    holds M ρ (bic p q) ↔ (holds M ρ p ↔ holds M ρ q) := by
  simp only [bic,both,holds_conj,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,holds,iff_iff_implies_and_implies]

theorem core_iff :
    holds M (empty M) core ↔
    (∀ a b, (∀ x, has M x a ↔ has M x b) → a=b) ∧
    (∀ x, ¬ has M x (z M)) ∧
    (∀ x y, has M y (s M x) ↔ y=x) ∧
    (∀ a b x, has M x (j M a b) ↔ has M x a ∨ has M x b) := by
  simp only [core,holds_conj,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  simp only [F0,F1,F2,F3,holds,eval_bic,eval_mem,eval_zero,eval_join,eval_sing,holds_disj,
    term,extend,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left]

def asPopulation (h : holds M (empty M) core) : Population (U M) (B M) where
  mem := has M
  zero := z M
  sing := s M
  join := j M
  ext := (core_iff M).1 h |>.1 _ _
  mem_zero := ((core_iff M).1 h).2.1
  mem_sing := ((core_iff M).1 h).2.2.1
  mem_join := ((core_iff M).1 h).2.2.2

def scope (n : Nat) : List Kind := List.replicate n who

def point : {n : Nat} → Fin n → Var (scope n) who
  | 0, i => nomatch i
  | n+1,i => Fin.cases .here (fun j => .there (point (n:=n) j)) i

def assign : {n : Nat} → (Fin n → U M) → Assignment M (scope n)
  | 0,_ => empty M
  | n+1,f => extend (assign (n:=n) (fun i => f i.succ)) (f 0)

theorem point_assign {n : Nat} (f : Fin n → U M) (i : Fin n) :
    assign M f (point i) = f i := by
  induction n with
  | zero => exact nomatch i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih (fun k => f k.succ) j

def atom {n : Nat} (i : Fin n) : Term L (scope n) who := .var (point i)

def inequality {n : Nat} (i k : Fin n) : Formula L (scope n) :=
  if i=k then .imp .bot .bot else (Formula.eq (atom i) (atom k)).neg

def distinct (n : Nat) :=
  conj ((List.finRange n).flatMap (fun i => (List.finRange n).map (inequality i)))

theorem distinct_iff {n : Nat} (t : Assignment M (scope n)) :
    holds M t (distinct n) ↔ Function.Injective (fun i : Fin n => t (point i)) := by
  rw [distinct,holds_conj]
  constructor
  · intro h i k e
    by_contra ne
    have hi : inequality i k ∈ (List.finRange n).flatMap
        (fun i => (List.finRange n).map (inequality i)) :=
      List.mem_flatMap.2 ⟨i,List.mem_finRange _,List.mem_map.2 ⟨k,List.mem_finRange _,rfl⟩⟩
    specialize h _ hi; rw [inequality,if_neg ne] at h
    exact h e
  · intro h p hp
    obtain ⟨i,_,hu⟩ := List.mem_flatMap.1 hp
    obtain ⟨k,_,rfl⟩ := List.mem_map.1 hu
    unfold inequality
    split
    · exact fun a => a
    · rename_i ne; exact fun e => ne (h e)

def size (n : Nat) : Sentence :=
  (both (distinct n) (covers ((List.finRange n).map atom))).close

theorem size_iff (n : Nat) :
    holds M (empty M) (size n) ↔ Nonempty (Fin n ≃ U M) := by
  have cov (t : Assignment M (scope n)) :
      holds M t (covers ((List.finRange n).map atom)) ↔
      Function.Surjective (fun i : Fin n => t (point i)) := by
    rw [holds_covers]
    constructor
    · intro h x
      obtain ⟨y,m,e⟩ := h x
      obtain ⟨i,_,rfl⟩ := List.mem_map.1 m
      exact ⟨i,e.symm⟩
    · intro h x
      obtain ⟨i,e⟩ := h x
      exact ⟨_,List.mem_map.2 ⟨i,List.mem_finRange _,rfl⟩,e.symm⟩
  simp only [size,holds_close,both,holds_conj,List.mem_cons,List.not_mem_nil,
    or_false,forall_eq_or_imp,forall_eq,distinct_iff,cov]
  constructor
  · rintro ⟨t,a,b⟩; exact ⟨Equiv.ofBijective _ ⟨a,b⟩⟩
  · rintro ⟨e⟩; refine ⟨assign M e,?_⟩
    simp only [point_assign]; exact e.bijective

def theory (n : Nat) : Sentence := both core (size n)

theorem theory_iff (n : Nat) :
    holds M (empty M) (theory n) ↔
    holds M (empty M) core ∧ Nonempty (Fin n ≃ U M) := by
  simp only [theory,both,holds_conj,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,size_iff]

abbrev carrier (n : Nat) : Kind → Type
  | who => Fin n
  | state => Fin n → Bool

def canon (n : Nat) : Model L where
  value := carrier n
  fn := by
    intro f
    cases f with
    | zero => exact fun _ _ => false
    | sing => exact fun a i => decide (i = a (0 : Fin 1))
    | join => exact fun a i => a (0 : Fin 2) i || a (1 : Fin 2) i
  pred := fun _ a => a (1 : Fin 2) (a (0 : Fin 2))

theorem canon_models (n : Nat) : holds (canon n) (empty _) (theory n) := by
  rw [theory_iff,core_iff]
  refine ⟨⟨?_,?_,?_,?_⟩,⟨Equiv.refl _⟩⟩
  · intro a b e
    change ∀ i : Fin n, a i = true ↔ b i = true at e
    exact funext (fun i => Bool.eq_iff_iff.mpr (e i))
  · intro x; exact Bool.false_ne_true
  · change ∀ x y : Fin n, decide (y=x) = true ↔ y=x
    exact fun _ _ => decide_eq_true_iff
  · intro a b i; exact Iff.of_eq (Bool.or_eq_true (a i) (b i))

def tab (n : Nat) : Tables (canon n) where
  enum k := by
    cases k with
    | who => exact List.finRange n
    | state => exact tuples (n:=n) (fun _ => Bool) (fun _ => [false,true])
  allNames := by
    intro k x
    cases k with
    | who => exact List.mem_finRange _
    | state =>
      exact tuples_all (n:=n) (fun _ => Bool) (fun _ => [false,true])
          (by intro _ z; cases z <;> simp) x
  eqDec k := by
    cases k with
    | who => exact inferInstanceAs (DecidableEq (Fin n))
    | state => exact inferInstanceAs (DecidableEq (Fin n → Bool))

variable {M} {n : Nat} (p : holds M (empty M) core) (e : Fin n ≃ U M)
local notation "P" => asPopulation M p

def realize (f : Fin n → Bool) : B M :=
  (P).fromList (((List.finRange n).filter f).map e)

theorem member_realize (f : Fin n → Bool) (i : Fin n) :
    has M (e i) (realize p e f) ↔ f i = true := by
  apply ((P).mem_fromList _ _).trans
  simp [e.injective.eq_iff]

include p in
theorem by_all (a b : B M) (h : ∀ i, has M (e i) a ↔ has M (e i) b) : a=b := by
  apply (P).ext
  intro x; obtain ⟨i,rfl⟩ := e.surjective x; exact h i

def via : ∀ k : Kind, (canon n).value k → M.value k
  | who => e
  | state => realize p e

theorem interpreted : (canon n).IsIso M (via p e) := by
  have rep := member_realize p e
  have eq := by_all p e
  have k := (core_iff M).1 p
  constructor
  · intro t; cases t with
    | who => exact fun _ _ he => e.injective he
    | state =>
      intro x y h
      change Fin n → Bool at x y
      change realize p e x = realize p e y at h
      apply funext
      intro i; apply Bool.eq_iff_iff.2
      rw [←rep,←rep,h]
  · intro t; cases t with
    | who => intro y; exact ⟨_, (e.apply_symm_apply y).symm⟩
    | state =>
      intro y
      refine ⟨fun i => M.pred () (Fin.cases (e i) (fun _ => y)),?_⟩
      apply eq
      intro i; exact (rep (fun r => M.pred () (Fin.cases (e r) (fun _ => y))) i).symm
  · intro f a; cases f with
    | zero =>
      have he : (M.fn Op.zero (fun i => via p e (L.fnArg Op.zero i) (a i))) = z M := by
        unfold z; congr 1; funext i; exact nomatch i
      refine he.trans ?_
      change z M = realize p e (fun _ => false)
      apply eq; intro i; rw [rep]; simp [k.2.1]
    | sing =>
      change Fin 1 → Fin n at a
      have ha : a = (fun _ => a 0) := by
        funext i; exact congrArg a (Subsingleton.elim _ _)
      have f : ∀ x : Fin n, s M (e x) = realize p e (fun i => decide (i=x)) := by
        intro x
        apply eq; intro i
        rw [rep,k.2.2.1,e.injective.eq_iff,decide_eq_true_iff]
      exact (congrArg (fun v : Fin 1 → Fin n => M.fn Op.sing (fun i => e (v i))) ha).trans (f (a 0))
    | join =>
      change Fin 2 → (Fin n → Bool) at a
      have he : (M.fn Op.join (fun i => realize p e (a i))) =
          j M (realize p e (a 0)) (realize p e (a 1)) := by
        unfold j; congr 1
        funext i; change Fin 2 at i
        have two : ∀ i : Fin 2, i=0 ∨ i=1 := by decide
        rcases two i with rfl | rfl <;> rfl
      refine he.trans ?_
      change j M (realize p e (a 0)) (realize p e (a 1)) =
        realize p e (fun i => a 0 i || a 1 i)
      apply eq; intro i
      rw [k.2.2.2,rep,rep,rep,Bool.or_eq_true]
  · intro u v; cases u
    have he : M.pred () (fun i => via p e (L.predArg () i) (v i)) =
        M.pred () (Fin.cases (e (v (0:Fin 2))) (fun _ => realize p e (v (1:Fin 2)))) := by
      congr 1; funext i; change Fin 2 at i
      have two : ∀ i : Fin 2, i=0 ∨ i=1 := by decide
      rcases two i with rfl|rfl <;> rfl
    exact he.trans (Bool.eq_iff_iff.2 (rep (v (1:Fin 2)) (v (0:Fin 2))))

def description (n : Nat) : Sentence :=
  Names.sentence alphabet (tab n) (Names.enumerate alphabet (tab n))

/-- The characteristic sentence is a sentence of the original signature,
with no new names or oracle predicates. It is equivalent to F0 through F4. -/
theorem describes (n : Nat) (N : Model L) :
    holds N (empty N) (description n) ↔ holds N (empty N) (theory n) := by
  constructor
  · intro h
    have d : Der [description n] (theory n) :=
      Names.diagram_elimination alphabet (tab n) _ (canon_models n)
    exact d.sound N (empty N) (fun q hq => (List.mem_singleton.1 hq).symm ▸ h)
  · intro h
    obtain ⟨v,⟨u⟩⟩ := (theory_iff N n).1 h
    exact (Names.sentence_iff alphabet (tab n) _ N).2 ⟨_,interpreted v u⟩

def verdict (n : Nat) (q : Sentence) := check (canon n) (tab n) (empty _) q

theorem derivable (n : Nat) (q : Sentence) :
    verdict n q = true ↔ Der [description n] q := by
  constructor
  · intro h
    exact Names.diagram_elimination alphabet (tab n) _ ((correct ..).1 h)
  · intro d
    exact (correct ..).2 (d.sound _ _ (fun b hb =>
      (List.mem_singleton.1 hb).symm ▸ (describes n _).2 (canon_models n)))

theorem decides (n : Nat) (q : Sentence) :
    verdict n q = true ↔
    ∀ N : Model L, holds N (empty N) (theory n) → holds N (empty N) q := by
  constructor
  · intro h N u
    exact ((derivable n q).1 h).sound N (empty N) (fun b hb =>
      (List.mem_singleton.1 hb).symm ▸ (describes n _).2 u)
  · intro h; exact (correct ..).2 (h (canon n) (canon_models n))

theorem dichotomy (n : Nat) (q : Sentence) :
    (Der [description n] q ∨ Der [description n] q.neg) ∧
    ¬ (Der [description n] q ∧ Der [description n] q.neg) := by
  rw [←derivable,←derivable]
  simp only [verdict,correct,holds_neg]
  tauto

/- An empty identity sort and the two bit-vector cases run through the
same code as the general theorem. -/
#guard verdict 0 (theory 0)
#guard verdict 2 (theory 2)
#guard !verdict 2 (theory 1)
#guard !verdict 0 (theory 1)
end MST.PopulationTheory
