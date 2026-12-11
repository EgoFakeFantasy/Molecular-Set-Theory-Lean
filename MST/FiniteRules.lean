import MST.Deduction
namespace MST.FOL
universe u
set_option autoImplicit false
variable {L:Language.{u}} {C D E:List L.sort} {s t:L.sort}

variable {Γ Δ:List (Formula L C)} {p q r : Formula L C} {M:Model L}
open Formula

namespace Formula
def disj : List (Formula L C) → Formula L C
  | [] => .bot
  | p::ps => p.neg.imp (disj ps)
def conj : List (Formula L C) → Formula L C
  | [] => Formula.imp .bot .bot
  | p::ps => (p.imp (conj ps).neg).neg
def imply : List (Formula L C) → Formula L C → Formula L C
  | [],q => q
  | p::ps,q => p.imp (imply ps q)
def ex (s:L.sort) (p:Formula L (s::C)) : Formula L C := (Formula.all s p.neg).neg
def close : {C:List L.sort} → Formula L C → Formula L []
  | [],p => p
  | s::_ ,p => close (ex s p)
def covers (xs:List (Term L C s)) :=
  Formula.all s (disj (xs.map (fun x=>Formula.eq (.var .here) (x.sub (Sub.wk s)))))
variable (M:Model L) (ρ:Assignment M C)
theorem holds_neg : holds M ρ p.neg ↔ ¬holds M ρ p := Iff.rfl
theorem holds_disj : holds M ρ (disj Γ) ↔ ∃ p∈Γ,holds M ρ p := by
  induction Γ with
  | nil => simp [disj,holds]
  | cons p ps ih =>
    rw [disj,holds,holds_neg,ih]; by_cases h:holds M ρ p <;> simp [h]
theorem holds_conj : holds M ρ (conj Γ) ↔ ∀ p∈Γ,holds M ρ p := by
  induction Γ with
  | nil => simp [conj,holds]
  | cons p ps ih =>
    rw [conj,holds_neg,holds,holds_neg,ih]; simp
theorem holds_imply : holds M ρ (imply Γ q) ↔ (∀ p∈Γ,holds M ρ p) → holds M ρ q := by
  induction Γ with
  | nil => simp [imply]
  | cons p ps ih => rw [imply,holds,ih]; simp [and_imp]
theorem holds_ex {f:Formula L (s::C)} : holds M ρ (ex s f) ↔ ∃ x,holds M (extend ρ x) f := by
  simp only [ex,holds_neg,holds]; simp
theorem holds_covers (xs:List (Term L C s)) :
    holds M ρ (covers xs) ↔ ∀ x:M.value s,∃ y∈xs,x=term M ρ y := by
  simp only [covers,holds,holds_disj,List.mem_map]
  constructor
  · intro h x
    obtain ⟨_,⟨y,hy,rfl⟩,e⟩ := h x
    rw [holds,Term.eval_sub,Sub.eval_wk] at e; exact ⟨y,hy,e⟩
  · intro h x
    obtain ⟨y,hy,e⟩ := h x
    refine ⟨_,⟨y,hy,rfl⟩,?_⟩
    rw [holds,Term.eval_sub,Sub.eval_wk]; exact e
theorem holds_close : holds M (empty M) p.close ↔ ∃ ρ:Assignment M C,holds M ρ p := by
  induction C with
  | nil =>
    constructor
    · exact fun h=>⟨empty M,h⟩
    · rintro ⟨u,h⟩
      have e : @u = @empty L M := by funext s i; exact nomatch i
      rw [e] at h; exact h
  | cons s C ih =>
    rw [close,ih]
    constructor
    · rintro ⟨u,h⟩
      obtain ⟨x,hx⟩ := (holds_ex _ _).1 h; exact ⟨extend u x,hx⟩
    · rintro ⟨u,h⟩
      let t : Assignment M C := fun {_} i=>u (.there i)
      refine ⟨@t,(holds_ex M t).2 ⟨u .here,?_⟩⟩
      have e : @extend L M C s t (u .here)=@u := by funext t i; cases i <;> rfl
      rw [e]; exact h
end Formula
namespace Der
theorem disj_elim (d:Der Γ (disj Δ)) (bs:∀ q∈Δ,Der (q::Γ) p) : Der Γ p := by
  induction Δ generalizing Γ with
  | nil => exact absurd d
  | cons q qs ih =>
    apply casesOnFormula q (bs q (List.mem_cons_self ..))
    have tail : Der (q.neg::Γ) (disj qs) := (d.add q.neg).mp here
    apply ih tail
    intro r hr
    apply (bs r (List.mem_cons_of_mem _ hr)).weak
    intro w hw
    rcases List.mem_cons.1 hw with rfl|h; exact List.mem_cons_self ..
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem conj_each (h:Der Γ (conj Δ)) (u:p∈Δ) : Der Γ p := by
  induction Δ with
  | nil => contradiction
  | cons q qs ih =>
    rcases List.mem_cons.1 u with rfl|u
    · apply contra
      apply (h.add _).mp
      exact impI (absurd ((here.add _).mp here))
    · apply ih _ u
      apply contra
      apply (h.add _).mp
      exact impI (here.add _)

/-- Expand an actual quantifier using the coverage sentence, ordinary
universal introduction/elimination, equality substitution, and cases. -/
theorem all_by_names {xs:List (Term L C s)} {f:Formula L (s::C)}
    (cover:Der Γ (covers xs)) (bs:∀ x∈xs,Der Γ (f.inst x)) : Der Γ (.all s f) := by
  apply allI
  let z := Term.var (L:=L) (C:=s::C) (s:=s) .here
  let p := disj (xs.map (fun x=>Formula.eq (.var .here) (x.sub (Sub.wk s))))
  have u : Der (Γ.map (weaken s)) ((p.sub (Sub.lift (Sub.wk s) s)).inst z) :=
    allE z (subs (Sub.wk s) cover)
  rw [show z = .var .here from rfl,fresh_inst] at u
  apply disj_elim u
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.1 ha
  have b : Der (Γ.map (weaken s)) ((f.inst x).weaken s) := subs (Sub.wk s) (bs x hx)
  rw [←weaken_inst] at b
  rw [←fresh_inst f]
  exact eqElim _ (eqS here) (b.add _)

theorem ex_step {f:Formula L (s::C)} (d:Der [f] (p.weaken s)) :
    Der [ex s f] p := by
  apply contra; apply (here.add _).mp
  apply allI; apply impI
  have k : Der (f::[p.neg, ex s f].map (weaken s)) ((p.weaken s).neg) := here.add _
  exact k.mp (d.cut (by intro a h; rw [List.mem_singleton.1 h]; exact here))
theorem eliminate_names {f:Formula L C} {q:Formula L []} (h:Der [f] (q.closed C)) :
    Der [f.close] q := by
  induction C with
  | nil => rw [closed_nil] at h; exact h
  | cons s C ih => rw [closed_cons] at h; exact ih (ex_step h)

theorem use_imply (h:Der Γ (imply Δ p)) (a:∀ q∈Δ,Der Γ q) : Der Γ p := by
  induction Δ with
  | nil => exact h
  | cons q qs ih => exact ih (h.mp (a q (List.mem_cons_self ..))) (fun r u=>a r (List.mem_cons_of_mem _ u))
end Der
end MST.FOL
