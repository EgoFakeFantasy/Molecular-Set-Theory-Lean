import MST.FiniteDiagram
namespace MST.FOL
universe u
set_option autoImplicit false
variable {L:Language.{u}} {C D E:List L.sort} {s t:L.sort}

variable {Γ Δ:List (Formula L C)} {p q r : Formula L C} {M:Model L}
open Formula

namespace Names
variable (k:Alphabet L) (tab:Tables M) (e:Names M)
local notation "Δ₀" => rows k tab e
theorem row_proofs :
    (∀ s,Der Δ₀ (cover tab e s)) ∧ (∀ s x y,Der Δ₀ (eqRow tab e s x y)) ∧
    (∀ f v,Der Δ₀ (fRow e f v)) ∧ (∀ p v,Der Δ₀ (pRow e p v)) :=
  (rows_iff k tab e (Der Δ₀)).1 (fun _ h=>Der.hyp h)
theorem eval_term_proof (ρ:Assignment M C) (x:Term L C s) :
    Der Δ₀ (.eq (x.sub (e.byValue ρ)) (e.name (term M ρ x))) := by
  induction x with
  | var i => exact Der.eqR (e.name (ρ i))
  | fn f v ih =>
    apply Der.eqT (Der.fnCongr f ih)
    exact (row_proofs k tab e).2.2.1 f _
/-- On every assignment, construct a derivation of exactly the appropriate
sign of the substituted formula. Each atomic step uses an actual table
row, and the quantified step invokes the derived finite expansion rule. -/
theorem expand (ρ:Assignment M C) (p:Formula L C) :
    (holds M ρ p → Der Δ₀ (p.sub (e.byValue ρ))) ∧
    (¬holds M ρ p → Der Δ₀ (p.sub (e.byValue ρ)).neg) := by
  have H := row_proofs k tab e
  induction p with
  | bot => exact ⟨False.elim,fun _=>.impI .here⟩
  | @eq C s x y =>
    have u := eval_term_proof k tab e ρ x
    have v := eval_term_proof k tab e ρ y
    have g := H.2.1 s (term M ρ x) (term M ρ y)
    simp only [holds,sub]
    constructor
    · intro h; rw [eqRow,ite_eq_left h] at g; exact u.eqT (g.eqT v.eqS)
    · intro h; rw [eqRow,ite_eq_right h] at g
      apply Der.impI
      apply (g.add _).mp
      exact (u.eqS.add _).eqT (Der.here.eqT (v.add _))
  | rel p v =>
    have ih := fun i=>eval_term_proof k tab e ρ (v i)
    have g := H.2.2.2 p (fun i=>term M ρ (v i))
    unfold pRow at g
    simp only [holds,sub]
    constructor
    · intro h; simp only [h,ite_true] at g
      exact Der.predCongr p (fun i=>(ih i).eqS) g
    · intro h; simp only [ite_eq_right h] at g
      apply Der.impI; apply (g.add _).mp
      exact Der.predCongr p (fun i=>(ih i).add _) .here
  | imp p q hp hq =>
    simp only [holds,sub]
    constructor
    · intro h
      by_cases v:holds M ρ p
      · exact Der.impI (((hq ρ).1 (h v)).add _)
      · exact ((hp ρ).2 v).imp_of_neg _
    · intro h
      have a:holds M ρ p := Classical.byContradiction (fun v=>h (fun k=>(v k).elim))
      exact ((hp ρ).1 a).not_imp ((hq ρ).2 (fun v=>h (fun _=>v)))
  | all s p ih =>
    simp only [holds,sub]
    constructor
    · intro h
      apply Der.all_by_names (H.1 s)
      intro x hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.1 hx
      rw [lift_inst,←e.extended]
      exact (ih (extend ρ v)).1 (h v)
    · intro h
      obtain ⟨x,hx⟩ := Classical.not_forall.1 h
      have no := (ih (extend ρ x)).2 hx
      rw [e.extended,←lift_inst] at no
      exact Der.impI ((no.add _).mp (Der.allE (e.name x) .here))

theorem diagram_elimination {p:Formula L []} (h:holds M (empty M) p) :
    Der [sentence k tab e] p := by
  have d := (expand k tab e (empty M) p).1 h
  rw [e.subst_closed] at d
  exact Der.eliminate_names (d.cut (fun _ u=>Der.here.conj_each u))

theorem signed_derivation (p:Formula L []) :
    if check M tab (empty M) p then Der [sentence k tab e] p
    else Der [sentence k tab e] p.neg := by
  split
  · rename_i h; exact diagram_elimination k tab e ((correct ..).1 h)
  · rename_i h; exact diagram_elimination k tab e (fun hp=>h ((correct ..).2 hp))
end Names

variable (k:Alphabet L)
def delta (c:Candidate L) : Formula L [] :=
  Names.sentence k c.2 (Names.enumerate k c.2)
def characteristic (K:List (Candidate L)) := disj (K.map (delta k))
theorem characteristic_iff (K:List (Candidate L)) (N:Model L) :
    holds N (empty N) (characteristic k K) ↔
    ∃ c∈K,∃ F,c.1.IsIso N F := by
  rw [characteristic,holds_disj]
  constructor
  · rintro ⟨_,a,h⟩; obtain ⟨c,hc,rfl⟩ := List.mem_map.1 a
    exact ⟨c,hc,(Names.sentence_iff ..).1 h⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨_,List.mem_map.2 ⟨c,hc,rfl⟩,(Names.sentence_iff ..).2 h⟩
theorem satisfies_class {K:List (Candidate L)} {c:Candidate L} (h:c∈K) :
    truth c (characteristic k K) :=
  (holds_disj ..).2 ⟨_,List.mem_map.2 ⟨c,h,rfl⟩,Names.models_own ..⟩
theorem prove_class {K:List (Candidate L)} {p:Formula L []}
    (h:∀ c∈K,truth c p) :
    Der [characteristic k K] p := by
  apply Der.disj_elim (Δ:=K.map (delta k)) Der.here
  intro q u
  obtain ⟨c,hc,rfl⟩ := List.mem_map.1 u
  have d := Names.diagram_elimination k c.2 (Names.enumerate k c.2) (h c hc)
  exact d.weak (by intro a ha; rw [List.mem_singleton.1 ha]; exact List.mem_cons_self ..)

/-- Decidable finite consequence coincides with actual ordinary derivability
from the characteristic sentence in the original many-sorted language. -/
theorem M2 (K:List (Candidate L)) (ps:List (Formula L [])) (p:Formula L []) :
    consequence K ps p=true ↔ Der (characteristic k K::ps) p := by
  rw [consequence_correct]
  constructor
  · intro h
    have t : Der [characteristic k K] (imply ps p) := by
      apply prove_class k
      intro c hc
      exact (holds_imply ..).2 (h c hc)
    have t' := t.weak (Δ:=characteristic k K::ps) (by
      intro q u; rw [List.mem_singleton.1 u]; exact List.mem_cons_self ..)
    exact t'.use_imply (fun q hq=>Der.hyp (List.mem_cons_of_mem _ hq))
  · intro h c hc hh
    apply h.sound c.1 (empty c.1); intro q hq
    rcases List.mem_cons.1 hq with rfl|hq
    · exact satisfies_class k hc
    · exact hh q hq

/-- Arbitrary premise sets have finite proof support. No effective
enumeration of an infinite arbitrary premise predicate is assumed. -/
theorem M3 (K:List (Candidate L)) (Γ:Formula L []→Prop) (p:Formula L []) :
    (∀ c∈K,(∀ q,Γ q→truth c q)→truth c p) ↔
    ∃ l:List (Formula L []), (∀ q∈l,Γ q) ∧ Der (characteristic k K::l) p := by
  constructor
  · intro h
    obtain ⟨l,u,e⟩ := arbitrary_finite_support K Γ p h
    exact ⟨l,u,(M2 k K l p).1 e⟩
  · rintro ⟨l,u,d⟩ c hc h
    exact (consequence_correct ..).1 ((M2 k K l p).2 d) c hc (fun q hq=>h q (u q hq))

def satisfiable (K:List (Candidate L)) (ps:List (Formula L [])) :=
  K.any (fun c=>ps.all (test c))
theorem satisfiable_correct (K:List (Candidate L)) (ps:List (Formula L [])) :
    satisfiable K ps=true ↔ ∃ c∈K,∀ q∈ps,truth c q := by
  simp [satisfiable,test,truth,correct]
theorem compact_class (K:List (Candidate L)) (Γ:Formula L []→Prop)
    (h:∀ l:List (Formula L []),(∀ q∈l,Γ q)→satisfiable K l=true) :
    ∃ c∈K,∀ q,Γ q→truth c q := by
  apply Classical.byContradiction; intro h'
  have ent : ∀ c∈K,(∀ q,Γ q→truth c q)→truth c .bot :=
    fun c hc p=>False.elim (h' ⟨c,hc,p⟩)
  obtain ⟨l,u,e⟩ := arbitrary_finite_support K Γ .bot ent
  obtain ⟨c,hc,h⟩ := (satisfiable_correct K l).1 (h l u)
  exact (consequence_correct ..).1 e c hc h
end MST.FOL
