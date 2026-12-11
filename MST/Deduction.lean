import MST.Substitution
namespace MST.FOL
universe u
set_option autoImplicit false
variable {L:Language.{u}} {C D E:List L.sort} {s t:L.sort}

variable {Γ Δ:List (Formula L C)} {p q r : Formula L C} {M:Model L}
open Formula

abbrev Formula.neg (p:Formula L C) := Formula.imp p .bot
/-- Ordinary finitary classical natural deduction with equality. Contexts
are finite lists. The cut premises and the congruence premises are indexed
only by the given finite list or the finite tuple of arguments. No rule
refers to a model, a truth table, or semantic consequence. -/
inductive Der {L:Language.{u}} : {C:List L.sort} → List (Formula L C) → Formula L C → Prop where
  | hyp {C:List L.sort} {Γ:List (Formula L C)} {p} : p∈Γ → Der Γ p
  | cut {C:List L.sort} {Γ Δ:List (Formula L C)} {p} : Der Γ p → (∀ q ∈ Γ, Der Δ q) → Der Δ p
  | subs {C D:List L.sort} {Γ:List (Formula L C)} {p} (σ:Sub L C D) : Der Γ p → Der (Γ.map (sub σ)) (sub σ p)
  | impI {C:List L.sort} {Γ:List (Formula L C)} {p q} : Der (p::Γ) q → Der Γ (p.imp q)
  | mp {C:List L.sort} {Γ:List (Formula L C)} {p q} : Der Γ (p.imp q) → Der Γ p → Der Γ q
  | absurd {C:List L.sort} {Γ:List (Formula L C)} {p} : Der Γ .bot → Der Γ p
  | casesOnFormula {C:List L.sort} {Γ:List (Formula L C)} (p:Formula L C) {q} :
      Der (p::Γ) q → Der (p.neg::Γ) q → Der Γ q
  | eqR {C:List L.sort} {s:L.sort} {Γ:List (Formula L C)} (x:Term L C s) : Der Γ (.eq x x)
  | eqS {C:List L.sort} {s:L.sort} {Γ:List (Formula L C)} {x y:Term L C s} : Der Γ (.eq x y) → Der Γ (.eq y x)
  | eqT {C:List L.sort} {s:L.sort} {Γ:List (Formula L C)} {x y z:Term L C s} :
      Der Γ (.eq x y) → Der Γ (.eq y z) → Der Γ (.eq x z)
  | fnCongr {C:List L.sort} {Γ:List (Formula L C)} (f:L.fn)
      {x y:(i:Fin (L.fnAr f)) → Term L C (L.fnArg f i)} :
      (∀ i,Der Γ (.eq (x i) (y i))) → Der Γ (.eq (.fn f x) (.fn f y))
  | predCongr {C:List L.sort} {Γ:List (Formula L C)} (f:L.pred)
      {x y:(i:Fin (L.predAr f)) → Term L C (L.predArg f i)} :
      (∀ i,Der Γ (.eq (x i) (y i))) → Der Γ (.rel f x) → Der Γ (.rel f y)
  | eqElim {C:List L.sort} {s:L.sort} {Γ:List (Formula L C)} {x y:Term L C s} (p:Formula L (s::C)) :
      Der Γ (.eq x y) → Der Γ (p.inst x) → Der Γ (p.inst y)
  | allI {C:List L.sort} {s:L.sort} {Γ:List (Formula L C)} {p:Formula L (s::C)} :
      Der (Γ.map (weaken s)) p → Der Γ (.all s p)
  | allE {C:List L.sort} {s:L.sort} {Γ:List (Formula L C)} {p:Formula L (s::C)} (x:Term L C s) :
      Der Γ (.all s p) → Der Γ (p.inst x)
namespace Der
theorem sound (h:Der Γ p) (M:Model L) (ρ:Assignment M C)
    (assm:∀ q∈Γ,holds M ρ q) : holds M ρ p := by
  induction h with
  | hyp h => exact assm _ h
  | cut _ _ ih jh => exact ih ρ (fun q h=>jh q h ρ assm)
  | subs σ _ ih =>
    apply (holds_sub M ρ _ _).2
    apply ih
    intro q h
    exact (holds_sub M ρ σ q).1 (assm _ (List.mem_map_of_mem h))
  | impI _ ih =>
    intro hp; apply ih; intro q h
    rcases List.mem_cons.1 h with rfl|h
    · exact hp
    · exact assm _ h
  | mp _ _ ih jh => exact ih ρ assm (jh ρ assm)
  | absurd _ ih => exact False.elim (ih ρ assm)
  | casesOnFormula p _ _ ih jh =>
    by_cases hp : holds M ρ p
    · apply ih; intro q h
      rcases List.mem_cons.1 h with rfl|h; exact hp; exact assm _ h
    · apply jh; intro q h
      rcases List.mem_cons.1 h with rfl|h; exact hp; exact assm _ h
  | eqR => rfl
  | eqS _ ih => exact Eq.symm (ih ρ assm)
  | eqT _ _ ih jh => exact Eq.trans (ih ρ assm) (jh ρ assm)
  | fnCongr f _ ih =>
    simp only [holds,term]
    exact congrArg (M.fn f) (funext fun i=>ih i ρ assm)
  | @predCongr C Γ f x y _ _ ih jh =>
    have e : (fun i=>term M ρ (x i))=(fun i=>term M ρ (y i)) := funext fun i=>ih i ρ assm
    rw [holds,←e]; exact jh ρ assm
  | @eqElim C s Γ x y p _ _ ih jh =>
    have e : term M ρ x=term M ρ y := ih ρ assm
    rw [holds_inst,←e]; exact (holds_inst M ρ p x).1 (jh ρ assm)
  | allI _ ih =>
    intro x; apply ih; intro q h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.1 h
    exact (holds_weaken M ρ _ x).2 (assm _ hp)
  | allE x _ ih => exact (holds_inst M ρ _ x).2 (ih ρ assm (term M ρ x))

theorem weak (h:Der Γ p) (u:Γ⊆Δ) : Der Δ p := h.cut (fun _ k=>hyp (u k))
theorem add (h:Der Γ p) (q:Formula L C) : Der (q::Γ) p :=
  h.weak (List.subset_cons_of_subset q (List.Subset.refl _))
theorem here : Der (p::Γ) p := hyp (List.mem_cons_self ..)
theorem applyHead (h:Der (p::Γ) q) (p':Der Γ p) : Der Γ q := (impI h).mp p'
theorem contra (h:Der (p.neg::Γ) .bot) : Der Γ p := casesOnFormula p here (absurd h)
theorem imp_of_neg (h:Der Γ p.neg) (q:Formula L C) : Der Γ (p.imp q) :=
  impI (absurd ((h.add p).mp here))
theorem not_imp (h:Der Γ p) (k:Der Γ q.neg) : Der Γ (p.imp q).neg :=
  impI ((k.add _).mp (here.mp (h.add _)))
end Der
end MST.FOL
