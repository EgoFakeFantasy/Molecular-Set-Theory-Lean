import MSTMath.Refinement
import Mathlib.Data.Fintype.Quotient

/-! Finite refinement with separating words and independent verification.
A refinement table can be indexed by pairs of states; its entries are
separating words, or none for equal blocks. -/
namespace MST.Refinement
variable {S I O : Type*} (step : I → S → S) (observe : S → O)
variable [DecidableEq O] (letters : List I)

def splitWord : Nat → S → S → Option (List I)
  | 0, x, y => if observe x = observe y then none else some []
  | k+1, x, y =>
    match splitWord k x y with
    | some w => some w
    | none => letters.findSome? fun i =>
        (splitWord k (step i x) (step i y)).map (i :: ·)

variable (complete : ∀ i, i ∈ letters)
include complete in
theorem no_split (k : Nat) (x y : S) :
    splitWord step observe letters k x y = none ↔ (eqv step observe k).r x y := by
  induction k generalizing x y with
  | zero => simp [splitWord,zero]
  | succ k ih =>
    rw [refine,splitWord,←ih]
    cases splitWord step observe letters k x y with
    | some w => simp
    | none =>
      simp only [List.findSome?_eq_none_iff, Option.map_eq_none_iff, ih,
        complete, true_implies, true_and]

theorem witnessed {k : Nat} {x y : S} {w : List I}
    (h : splitWord step observe letters k x y = some w) :
    w.length ≤ k ∧ observe (execute step x w) ≠ observe (execute step y w) := by
  induction k generalizing x y w with
  | zero =>
    rw [splitWord] at h
    split at h
    · contradiction
    · simp only [Option.some.injEq] at h; subst w
      exact ⟨le_rfl,by assumption⟩
  | succ k ih =>
    rw [splitWord] at h
    cases e : splitWord step observe letters k x y with
    | some v =>
      rw [e] at h; change some v = some w at h
      cases h
      exact ⟨Nat.le.step (ih e).1,(ih e).2⟩
    | none =>
      rw [e] at h
      obtain ⟨i,_,hh⟩ := List.exists_of_findSome?_eq_some h
      cases f : splitWord step observe letters k (step i x) (step i y) with
      | none => simp [f] at hh
      | some v =>
        simp only [f,Option.map_some,Option.some.injEq] at hh
        subst w; exact ⟨Nat.succ_le_succ (ih f).1,(ih f).2⟩

variable [Fintype S]
instance atZero : DecidableRel (eqv step observe 0).r :=
  fun x y => decidable_of_iff _ (zero step observe x y).symm

def rounds := Fintype.card S - Fintype.card (Quotient (eqv step observe 0))

theorem rounds_eq : rounds step observe = Nat.card S - blockCount step observe 0 := by
  simp [rounds,blockCount,Nat.card_eq_fintype_card]

def separate (x y : S) : Option (List I) :=
  splitWord step observe letters (rounds step observe) x y

include complete in
theorem separate_correct (x y : S) :
    separate step observe letters x y = none ↔
      ∀ w, observe (execute step x w) = observe (execute step y w) := by
  rw [separate,rounds_eq,no_split _ _ _ complete, O8]

theorem separate_sound {x y : S} {w : List I}
    (h : separate step observe letters x y = some w) :
    w.length ≤ Nat.card S - blockCount step observe 0 ∧
    observe (execute step x w) ≠ observe (execute step y w) := by
  rw [separate,rounds_eq] at h
  exact witnessed step observe letters h

/-- A claimed quotient with transitions and readouts. Only *representatives*
of distinct classes need to be distinguished. -/
structure Certificate (B : Type*) where
  color : S → B
  repr : B → S
  transition : I → B → B
  output : B → O
  test : B → B → List I

variable {B : Type*} (D : Certificate (S:=S) (O:=O) (I:=I) B)
def Valid :=
  (∀ b, D.color (D.repr b) = b) ∧
  (∀ i x, D.color (step i x) = D.transition i (D.color x)) ∧
  (∀ x, observe x = D.output (D.color x)) ∧
  (∀ b c, b ≠ c → observe (execute step (D.repr b) (D.test b c)) ≠
    observe (execute step (D.repr c) (D.test b c)))

omit [DecidableEq O] [Fintype S] in
theorem certificate_correct (ok : Valid step observe D) (x y : S) :
    D.color x = D.color y ↔ ∀ w, observe (execute step x w) = observe (execute step y w) := by
  have read (a b : S) (h : D.color a = D.color b) (w : List I) :
      observe (execute step a w) = observe (execute step b w) := by
    induction w generalizing a b with
    | nil => rw [execute,execute,ok.2.2.1,ok.2.2.1,h]
    | cons i w ih => exact ih _ _ (by rw [ok.2.1,ok.2.1,h])
  refine ⟨read x y,fun h => ?_⟩
  by_contra ne
  exact ok.2.2.2 _ _ ne ((read _ x (ok.1 _) _).trans ((h _).trans (read _ y (ok.1 _) _).symm))

def checkCertificate [Fintype I] [Fintype B] [DecidableEq B] : Bool :=
  decide ((∀ b, D.color (D.repr b) = b) ∧
    (∀ i x, D.color (step i x) = D.transition i (D.color x)) ∧
    (∀ x, observe x = D.output (D.color x)) ∧
    (∀ b c, b ≠ c → observe (execute step (D.repr b) (D.test b c)) ≠
      observe (execute step (D.repr c) (D.test b c))))

theorem checker_iff [Fintype I] [Fintype B] [DecidableEq B] :
    checkCertificate step observe D = true ↔ Valid step observe D := by
  rw [checkCertificate,decide_eq_true_eq]; rfl

def four (_ : Unit) (x : Fin 4) : Fin 4 := ⟨(x.val+1)%4,by omega⟩
def last (x : Fin 4) : Bool := x == 3
#guard rounds four last == 2
#guard separate four last [()] 0 1 == some [(),()]
#guard separate four last [()] 0 0 == none
end MST.Refinement
