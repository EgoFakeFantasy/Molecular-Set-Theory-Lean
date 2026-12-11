import MST.DiagramProofs
namespace MST.FOL
universe u
set_option autoImplicit false
variable {L:Language.{u}} {C D E:List L.sort} {s t:L.sort}

universe v
namespace FiniteProduct
variable {I:Type u} {B:I → Type v} [DecidableEq I]
def choices (e:∀ i,List (B i)) : (xs:List I) → List (∀ i,i∈xs → B i)
  | [] => [fun _ h=>False.elim (List.not_mem_nil h)]
  | a::xs => (e a).flatMap fun b=>(choices e xs).map (fun f i h=>
      if p:i=a then p.symm ▸ b else f i ((List.mem_cons.1 h).resolve_left p))
theorem choices_complete (e:∀ i,List (B i)) (h:∀ i x,x∈e i) (f:∀i,B i) (xs:List I) :
    (fun i (_:i∈xs)=>f i)∈choices e xs := by
  induction xs with
  | nil =>
    rw [choices,List.mem_singleton]
    funext a h; exact False.elim (List.not_mem_nil h)
  | cons a xs ih =>
    rw [choices,List.mem_flatMap]
    refine ⟨f a,h _ _,List.mem_map.2 ⟨_,ih,?_⟩⟩
    funext i hi; split
    · subst i; rfl
    · rfl

def functions (xs:List I) (h:∀ i,i∈xs) (e:∀ i,List (B i)) : List (∀i,B i) :=
  (choices e xs).map (fun f i=>f i (h i))
theorem complete (xs:List I) (h:∀ i,i∈xs) (e:∀ i,List (B i)) (u:∀ i x,x∈e i) (f:∀i,B i) :
    f∈functions xs h e :=
  List.mem_map.2 ⟨_,choices_complete e u f xs,rfl⟩

@[instance_reducible] def tupleEq {n:Nat} {B:Fin n→Type u}
    (d:∀ i,DecidableEq (B i)) : DecidableEq (∀i,B i) := fun f g=>by
  letI := d
  exact if h : ∀ i,f i=g i then isTrue (funext h) else isFalse (fun h'=>h (congrFun h'))
end FiniteProduct
/-- Finite carriers and names given independently of all interpretations. -/
structure Carriers (L:Language.{u}) where
  value : L.sort → Type u
  enum : ∀ s,List (value s)
  allNames : ∀ s x,x∈enum s
  eqDec : ∀ s,DecidableEq (value s)
namespace Carriers
variable (V:Carriers L)
abbrev Inputs (f:L.fn) := (i:Fin (L.fnAr f)) → V.value (L.fnArg f i)
abbrev Args (p:L.pred) := (i:Fin (L.predAr p)) → V.value (L.predArg p i)
abbrev FnTable := (f:L.fn) → V.Inputs f → V.value (L.fnOut f)
abbrev PredTable := (p:L.pred) → V.Args p → Bool
def fnRows (f:L.fn) := tuples (fun i=>V.value (L.fnArg f i)) (fun _=>V.enum _)
def predRows (p:L.pred) := tuples (fun i=>V.value (L.predArg p i)) (fun _=>V.enum _)
theorem fnRows_all (f:L.fn) (x:V.Inputs f) : x∈V.fnRows f :=
  tuples_all _ _ (fun _ y=>V.allNames _ y) _
theorem predRows_all (p:L.pred) (x:V.Args p) : x∈V.predRows p :=
  tuples_all _ _ (fun _ y=>V.allNames _ y) _
def fnRowTables (f:L.fn) : List (V.Inputs f → V.value (L.fnOut f)) := by
  letI : DecidableEq (V.Inputs f) := FiniteProduct.tupleEq (fun i=>V.eqDec _)
  exact FiniteProduct.functions (V.fnRows f) (V.fnRows_all f) (fun _=>V.enum _)
def predRowTables (p:L.pred) : List (V.Args p → Bool) := by
  letI : DecidableEq (V.Args p) := FiniteProduct.tupleEq (fun i=>V.eqDec _)
  exact FiniteProduct.functions (V.predRows p) (V.predRows_all p) (fun _=>[false,true])
theorem fnRowTables_all (f:L.fn) (x:V.Inputs f→V.value (L.fnOut f)) : x∈V.fnRowTables f := by
  letI : DecidableEq (V.Inputs f) := FiniteProduct.tupleEq (fun i=>V.eqDec _)
  exact FiniteProduct.complete _ _ _ (fun _ y=>V.allNames _ y) _
theorem predRowTables_all (p:L.pred) (x:V.Args p→Bool) : x∈V.predRowTables p := by
  letI : DecidableEq (V.Args p) := FiniteProduct.tupleEq (fun i=>V.eqDec _)
  exact FiniteProduct.complete _ _ _ (by intro i y; cases y <;> simp) _
def candidate (f:V.FnTable) (p:V.PredTable) : Candidate L :=
  ⟨⟨V.value,f,p⟩,V.enum,fun x=>V.allNames _ x,V.eqDec⟩
variable (k:Alphabet L) [DecidableEq L.fn] [DecidableEq L.pred]
def fnTables : List V.FnTable := FiniteProduct.functions k.fns k.fnAll V.fnRowTables
def predTables : List V.PredTable := FiniteProduct.functions k.preds k.predAll V.predRowTables
/-- An actual finite list, not the assumption that a model list exists. -/
def expansions : List (Candidate L) :=
  (V.fnTables k).flatMap (fun f=>(V.predTables k).map (V.candidate f))
theorem expansions_iff (c:Candidate L) :
    c∈V.expansions k ↔ ∃ f p,c=V.candidate f p := by
  simp only [expansions,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨f,_,p,_,rfl⟩; exact ⟨f,p,rfl⟩
  · rintro ⟨f,p,rfl⟩
    exact ⟨f,FiniteProduct.complete _ _ _ V.fnRowTables_all f,p,
      FiniteProduct.complete _ _ _ V.predRowTables_all p,rfl⟩
def candidates (accept:Candidate L → Bool) := (V.expansions k).filter accept
theorem candidates_iff (accept:Candidate L → Bool) (c:Candidate L) :
    c∈V.candidates k accept ↔ (∃ f p,c=V.candidate f p) ∧ accept c=true := by
  rw [candidates,List.mem_filter,expansions_iff]
end Carriers
namespace FiniteExample
/-- A unary function and a unary predicate on two named elements produce
sixteen different tables. The class is decisive for consequence, not
negation-complete for each individual sentence. -/
abbrev lang : Language := ⟨Unit,Unit,Unit,fun _=>1,fun _=>1,fun _ _=>(),fun _=>(),fun _ _=>()⟩
def signature : Alphabet lang :=
  ⟨[()],[()],[()],by simp [lang],by simp [lang],by simp [lang],inferInstanceAs (DecidableEq Unit)⟩
def two : Carriers lang := ⟨fun _=>Bool,fun _=>[false,true],by intro s x; cases x <;> simp,
  fun _=>inferInstanceAs (DecidableEq Bool)⟩
def models : List (Candidate lang) := by
  letI : DecidableEq lang.fn := inferInstanceAs (DecidableEq Unit)
  letI : DecidableEq lang.pred := inferInstanceAs (DecidableEq Unit)
  exact two.expansions signature
def allPositive : Formula lang [] := .all () (.rel () (fun _=>.var .here))
#guard models.length == 16
#guard satisfiable models [allPositive]
#guard !satisfiable models [allPositive,allPositive.neg]
#guard !consequence models [] allPositive
#guard !consequence models [] allPositive.neg
#guard consequence models [allPositive] allPositive
#guard consequence [] [] allPositive
#guard models.all (fun c=>test c (delta signature c))
end FiniteExample
end MST.FOL
