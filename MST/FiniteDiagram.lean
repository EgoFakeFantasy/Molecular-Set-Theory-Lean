import MST.Names
namespace MST.FOL
universe u
set_option autoImplicit false
variable {L:Language.{u}} {C D E:List L.sort} {s t:L.sort}

variable {Γ Δ:List (Formula L C)} {p q r : Formula L C} {M:Model L}
open Formula

namespace Names
variable (k:Alphabet L) (tab:Tables M) (e:Names M)
def cover (s:L.sort) := covers ((tab.enum s).map (fun x=>e.name x))
def eqRow (s:L.sort) (x y:M.value s) : Formula L e.C :=
  @ite _ (x=y) (tab.eqDec s x y) (Formula.eq (e.name x) (e.name y)) (Formula.eq (e.name x) (e.name y)).neg
def fRow (f:L.fn) (v:∀i,M.value (L.fnArg f i)) :=
  Formula.eq (.fn f (fun i=>e.name (v i))) (e.name (M.fn f v))
def pRow (p:L.pred) (v:∀i,M.value (L.predArg p i)) : Formula L e.C :=
  let a := Formula.rel p (fun i=>e.name (v i))
  if M.pred p v then a else a.neg
def fTuples (f:L.fn) :=
  tuples (fun i=>M.value (L.fnArg f i)) (fun i=>tab.enum (L.fnArg f i))
def pTuples (p:L.pred) :=
  tuples (fun i=>M.value (L.predArg p i)) (fun i=>tab.enum (L.predArg p i))
/-- An ordinary finite list of formulas: exhaustion, equality and inequality
of names, function tables, and signed relation tables. -/
def rows : List (Formula L e.C) :=
  k.sorts.map (cover tab e) ++
  (k.sorts.flatMap fun s=>(tab.enum s).flatMap fun x=>(tab.enum s).map (eqRow tab e s x)) ++
  (k.fns.flatMap fun f=>(fTuples tab f).map (fRow e f)) ++
  (k.preds.flatMap fun p=>(pTuples tab p).map (pRow e p))

theorem rows_iff (P:Formula L e.C → Prop) :
    (∀ a ∈ rows k tab e,P a) ↔
    (∀ s,P (cover tab e s)) ∧ (∀ s x y,P (eqRow tab e s x y)) ∧
    (∀ f v,P (fRow e f v)) ∧ (∀ p v,P (pRow e p v)) := by
  have F (f:L.fn) (v:∀i,M.value (L.fnArg f i)) : v∈fTuples tab f :=
    tuples_all _ _ (fun _ x=>tab.allNames x) _
  have R (p:L.pred) (v:∀i,M.value (L.predArg p i)) : v∈pTuples tab p :=
    tuples_all _ _ (fun _ x=>tab.allNames x) _
  constructor
  · intro h
    refine ⟨fun s=>h _ ?_,fun s x y=>h _ ?_,fun f v=>h _ ?_,fun p v=>h _ ?_⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨s,k.sortAll s,rfl⟩)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨s,k.sortAll s,List.mem_flatMap.2
          ⟨x,tab.allNames x,List.mem_map.2 ⟨y,tab.allNames y,rfl⟩⟩⟩)))
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨f,k.fnAll f,List.mem_map.2 ⟨v,F _ v,rfl⟩⟩))
    · exact List.mem_append_right _ (List.mem_flatMap.2
        ⟨p,k.predAll p,List.mem_map.2 ⟨v,R _ v,rfl⟩⟩)
  · rintro ⟨A,B,C,D⟩ a h
    simp only [rows,List.mem_append,List.mem_flatMap,List.mem_map] at h
    rcases h with ((⟨s,_,rfl⟩|⟨s,_,x,_,y,_,rfl⟩)|⟨f,_,v,_,rfl⟩)|⟨p,_,v,_,rfl⟩
    · exact A s
    · exact B s x y
    · exact C f v
    · exact D p v

end Names

structure Model.IsIso (M N:Model L) (F:∀ s,M.value s → N.value s) : Prop where
  inj : ∀ s x y,F s x=F s y → x=y
  onto : ∀ s y,∃ x,y=F s x
  fn : ∀ f v,N.fn f (fun i=>F _ (v i))=F _ (M.fn f v)
  pred : ∀ p v,N.pred p (fun i=>F _ (v i))=M.pred p v

namespace Names
variable (k:Alphabet L) (tab:Tables M) (e:Names M)
def read (N:Model L) (ρ:Assignment N e.C) (s:L.sort) (x:M.value s) :=
  term N ρ (e.name x)
theorem diagram_semantics (N:Model L) (ρ:Assignment N e.C) :
    (∀ p∈rows k tab e,holds N ρ p) ↔ M.IsIso N (e.read N ρ) := by
  rw [rows_iff]
  constructor
  · rintro ⟨C,D,F,P⟩
    constructor
    · intro s x y h
      by_cases eq:x=y
      · exact eq
      · have k := D s x y
        rw [eqRow,ite_eq_right eq,holds_neg] at k; exact (k h).elim
    · intro s y
      obtain ⟨z,h,hz⟩ := (holds_covers _ _ _).1 (C s) y
      obtain ⟨x,_,rfl⟩ := List.mem_map.1 h
      exact ⟨x,hz⟩
    · exact F
    · intro p v
      have h := P p v
      unfold pRow at h
      cases r:M.pred p v with
      | true => simp only [r,ite_true] at h; exact h
      | false =>
        simp only [r,Bool.false_eq_true,ite_false,holds_neg,holds] at h
        exact Bool.eq_false_iff.2 h
  · intro h
    refine ⟨?_,?_,h.fn,?_⟩
    · intro s; apply (holds_covers _ _ _).2
      intro y
      obtain ⟨x,hx⟩ := h.onto s y
      exact ⟨_,List.mem_map.2 ⟨x,tab.allNames x,rfl⟩,hx⟩
    · intro s x y
      unfold eqRow; split
      · subst y; exact Eq.refl _
      · rename_i u
        exact fun e'=>u (h.inj s x y e')
    · intro p v
      have e' := h.pred p v
      unfold pRow
      cases r:M.pred p v with
      | true => simp only [ite_true]; exact e'.trans r
      | false =>
        simp only [Bool.false_eq_true,ite_false,holds_neg,holds]
        exact Bool.eq_false_iff.1 (e'.trans r)
def sentence : Formula L [] := (conj (rows k tab e)).close
/-- Each finite characteristic sentence is in the original language and
its witnesses enumerate exactly a sortwise isomorphism, not just a map
preserving the positive tables. -/
theorem sentence_iff (N:Model L) :
    holds N (empty N) (sentence k tab e) ↔ ∃ F, M.IsIso N F := by
  rw [sentence,holds_close]
  constructor
  · rintro ⟨ρ,hρ⟩
    exact ⟨_,(diagram_semantics k tab e N ρ).1 ((holds_conj N ρ).1 hρ)⟩
  · rintro ⟨F,h⟩
    let ρ : Assignment N e.C := fun {s} i=>F s (e.val i)
    refine ⟨@ρ,(holds_conj N ρ).2 ((diagram_semantics k tab e N ρ).2 ?_)⟩
    have eq : e.read N ρ = F := by
      funext s x; exact congrArg (F s) (e.hit s x)
    rw [eq]; exact h
theorem models_own : holds M (empty M) (sentence k tab e) :=
  (sentence_iff k tab e M).2 ⟨fun _ x=>x,fun_iso⟩
  where
    fun_iso : M.IsIso M (fun _ x => x) :=
      ⟨fun _ _ _ h=>h,fun _ x=>⟨x,rfl⟩,fun _ _=>rfl,fun _ _=>rfl⟩
end Names
end MST.FOL
