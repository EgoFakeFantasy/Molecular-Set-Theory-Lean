import MST.FiniteSemantics
namespace MST.FOL
universe u
/-- Many-sorted first-order syntax. Symbols have finite arities whose input
sorts may repeat. Bound variables are intrinsically typed de Bruijn indices. -/
structure Language where
  sort : Type u
  fn : Type u
  pred : Type u
  fnAr : fn → Nat
  predAr : pred → Nat
  fnArg : (f : fn) → Fin (fnAr f) → sort
  fnOut : fn → sort
  predArg : (p : pred) → Fin (predAr p) → sort

inductive Var {S : Type u} : List S → S → Type u where
  | here : Var (s :: c) s
  | there : Var c t → Var (s :: c) t

inductive Term (L : Language.{u}) (C : List L.sort) : L.sort → Type u where
  | var : Var C s → Term L C s
  | fn (f : L.fn) (args : (i : Fin (L.fnAr f)) → Term L C (L.fnArg f i)) : Term L C (L.fnOut f)

inductive Formula (L : Language.{u}) : List L.sort → Type u where
  | bot : Formula L C
  | eq {s} : Term L C s → Term L C s → Formula L C
  | rel (p : L.pred) (xs : (i : Fin (L.predAr p)) → Term L C (L.predArg p i)) : Formula L C
  | imp : Formula L C → Formula L C → Formula L C
  | all (s : L.sort) : Formula L (s::C) → Formula L C

/-- Values, tables and full lists are separate from the formulas and their truth. -/
structure Model (L : Language.{u}) where
  value : L.sort → Type u
  fn : (f : L.fn) → ((i : Fin (L.fnAr f)) → value (L.fnArg f i)) → value (L.fnOut f)
  pred : (p : L.pred) → ((i : Fin (L.predAr p)) → value (L.predArg p i)) → Bool

variable {L : Language.{u}}
abbrev Assignment (M : Model L) (C : List L.sort) := {s : L.sort} → Var C s → M.value s
def empty (M : Model L) : Assignment M [] := fun {_} v => nomatch v
def extend {M : Model L} {C : List L.sort} {s : L.sort} (ρ : Assignment M C) (x : M.value s) :
    Assignment M (s::C)
  | _, .here => x
  | _, .there i => ρ i

def term (M : Model L) {C s} (ρ : Assignment M C) : Term L C s → M.value s
  | .var i => ρ i
  | .fn f v => M.fn f (fun i => term M ρ (v i))

def holds (M : Model L) {C} (ρ : Assignment M C) : Formula L C → Prop
  | .bot => False
  | .eq t r => term M ρ t = term M ρ r
  | .rel p ts => M.pred p (fun i => term M ρ (ts i)) = true
  | .imp f g => holds M ρ f → holds M ρ g
  | .all _ f => ∀ x, holds M (extend ρ x) f

structure Tables (M : Model L) where
  enum : (s : L.sort) → List (M.value s)
  allNames : ∀ {s} (x : M.value s), x ∈ enum s
  eqDec : (s : L.sort) → DecidableEq (M.value s)

def check (M : Model L) (tab : Tables M) {C} (ρ : Assignment M C) : Formula L C → Bool
  | .bot => false
  | .eq (s:=s) t r => @decide (term M ρ t = term M ρ r) (tab.eqDec s _ _)
  | .rel p ts => M.pred p (fun i => term M ρ (ts i))
  | .imp f g => !(check M tab ρ f) || check M tab ρ g
  | .all s f => (tab.enum s).all (fun x => check M tab (extend ρ x) f)

theorem correct (M : Model L) (tab : Tables M) {C} (ρ : Assignment M C) (f : Formula L C) :
    check M tab ρ f = true ↔ holds M ρ f := by
  induction f with
  | bot => simp [check,holds]
  | eq x y => simp [check,holds]
  | rel p ts => rfl
  | imp f g hf hg =>
    specialize hf ρ; specialize hg ρ
    simp only [check,holds]
    cases ef : check M tab ρ f <;> cases eg : check M tab ρ g <;> simp_all
  | all s f ih =>
    simp only [check,holds,List.all_eq_true]
    exact ⟨fun h x => (ih (extend ρ x)).1 (h x (tab.allNames x)),
      fun h x _ => (ih (extend ρ x)).2 (h x)⟩

abbrev Candidate (L : Language.{u}) := (M : Model L) × Tables M
def truth (c : Candidate L) (f : Formula L []) := holds c.1 (empty c.1) f
def test (c : Candidate L) (f : Formula L []) := check c.1 c.2 (empty c.1) f

def consequence (cands : List (Candidate L)) (premises : List (Formula L [])) (goal : Formula L []) :=
  cands.all (fun M => !(premises.all (test M)) || test M goal)
theorem consequence_correct (ws : List (Candidate L)) (p : List (Formula L [])) (g : Formula L []) :
    consequence ws p g = true ↔ ∀ M ∈ ws, (∀ f ∈ p, truth M f) → truth M g := by
  simp only [consequence,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro h M hm hp
    have ep : p.all (test M) = true := List.all_eq_true.2 (fun f hf => (correct _ _ _ _).2 (hp f hf))
    rcases h M hm with hh|hh
    · simp [ep] at hh
    · exact (correct _ _ _ _).1 hh
  · intro h M hm
    cases e : p.all (test M) with
    | false => exact Or.inl rfl
    | true => exact Or.inr ((correct _ _ _ _).2 (h M hm (fun f hf => (correct _ _ _ _).1 (List.all_eq_true.1 e f hf))))

theorem arbitrary_finite_support (ws : List (Candidate L)) (Γ : Formula L [] → Prop) (g : Formula L [])
    (h : ∀ M ∈ ws, (∀ f, Γ f → truth M f) → truth M g) :
    ∃ l : List (Formula L []), (∀ f ∈ l, Γ f) ∧ consequence ws l g = true := by
  obtain ⟨l,sub,ent⟩ := MST.FiniteSemantics.finite_support ws truth Γ g h
  exact ⟨l,sub,(consequence_correct _ _ _).2 ent⟩
end MST.FOL

