import MST.FiniteRules
namespace MST.FOL
universe u
set_option autoImplicit false
variable {L:Language.{u}} {C D E:List L.sort} {s t:L.sort}

variable {Γ Δ:List (Formula L C)} {p q r : Formula L C} {M:Model L}
open Formula

/-- Actual finite symbol lists, not a given list of truth values. -/
structure Alphabet (L:Language.{u}) where
  sorts : List L.sort
  fns : List L.fn
  preds : List L.pred
  sortAll : ∀ s, s∈sorts
  fnAll : ∀ f, f∈fns
  predAll : ∀ p, p∈preds
  sortEq : DecidableEq L.sort
/-- A finite dependent product is enumerated by a sequence of finite
choices. Repeated table entries cause no problem. -/
def tuples : {n:Nat} → (B:Fin n → Type u) → ((i:Fin n) → List (B i)) → List ((i:Fin n) → B i)
  | 0,_,_ => [fun i=>nomatch i]
  | n+1,B,enum => (enum 0).flatMap fun x=>
      (tuples (n:=n) (fun i=>B i.succ) (fun i=>enum i.succ)).map (fun r=>Fin.cases x r)
theorem tuples_all {n:Nat} (B:Fin n → Type u) (e:(i:Fin n) → List (B i))
    (h:∀ i x,x∈e i) (f:(i:Fin n) → B i) : f∈tuples B e := by
  induction n with
  | zero =>
    rw [tuples,List.mem_singleton]; funext i; exact nomatch i
  | succ n ih =>
    rw [tuples,List.mem_flatMap]
    refine ⟨f 0,h _ _,List.mem_map.2 ⟨fun i=>f i.succ,ih _ _ (fun i x=>h _ _) _,?_⟩⟩
    funext i; cases i using Fin.cases <;> rfl

structure Names (M:Model L) where
  C : List L.sort
  ref : (s:L.sort) → M.value s → Var C s
  val : Assignment M C
  hit : ∀ s x,val (ref s x)=x
namespace Names
abbrev Pair (M:Model L) := (s:L.sort) × M.value s
def decode (M:Model L) : (xs:List (Pair M)) → Assignment M (xs.map Sigma.fst)
  | [] => empty M
  | ⟨_,x⟩::xs => extend (decode M xs) x
def findName (M:Model L) [DecidableEq (Pair M)] (u:Pair M) : (xs:List (Pair M)) →
    u∈xs → { i:Var (xs.map Sigma.fst) u.1 // decode M xs i = u.2 }
  | [],h => False.elim (List.not_mem_nil h)
  | v::xs,h =>
    if e : u=v then by
      subst u
      exact ⟨.here,rfl⟩
    else
      let j := findName M u xs ((List.mem_cons.1 h).resolve_left e)
      ⟨.there j.val,j.property⟩
def enumerate (k:Alphabet L) (tab:Tables M) : Names M := by
  letI := k.sortEq
  letI : ∀ s,DecidableEq (M.value s) := tab.eqDec
  let xs : List (Pair M) := k.sorts.flatMap (fun s=>(tab.enum s).map (Sigma.mk s))
  have present (s:L.sort) (x:M.value s) : (⟨s,x⟩:Pair M)∈xs :=
    List.mem_flatMap.2 ⟨s,k.sortAll s,List.mem_map.2 ⟨x,tab.allNames x,rfl⟩⟩
  exact ⟨_,fun s x=>(findName M ⟨s,x⟩ xs (present s x)).val,decode M xs,
    fun s x=>(findName M ⟨s,x⟩ xs (present s x)).property⟩
variable (e:Names M)
def name {s} (x:M.value s) : Term L e.C s := .var (e.ref s x)
def byValue (ρ:Assignment M C) : Sub L C e.C := fun _ i=>e.name (ρ i)
theorem term_name {s} (x:M.value s) : term M e.val (e.name x)=x := e.hit _ _
theorem extended (ρ:Assignment M C) (x:M.value s) :
    e.byValue (extend ρ x) = Sub.put (e.byValue ρ) (e.name x) := by
  funext t i; cases i <;> rfl
theorem subst_closed (p:Formula L []) :
    p.sub (e.byValue (empty M))=p.closed e.C := by
  unfold closed; congr 1; funext t i; exact nomatch i
end Names
end MST.FOL
