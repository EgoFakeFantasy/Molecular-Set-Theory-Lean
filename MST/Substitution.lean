import MST.FirstOrder
namespace MST.FOL
universe u
set_option autoImplicit false
variable {L:Language.{u}} {C D E:List L.sort} {s t:L.sort}

/-- Simultaneous capture-avoiding substitution; variables of different
sorts cannot be interchanged unless their sort indices agree. -/
abbrev Sub (L:Language.{u}) (C D:List L.sort) := ∀ s, Var C s → Term L D s
abbrev Ren (L:Language.{u}) (C D:List L.sort) := ∀ s, Var C s → Var D s

namespace Term
def rename (r:Ren L C D) {s} : Term L C s → Term L D s
  | .var i => .var (r _ i)
  | .fn f v => .fn f (fun i=>rename r (v i))
def sub (σ:Sub L C D) {s} : Term L C s → Term L D s
  | .var i => σ _ i
  | .fn f v => .fn f (fun i=>sub σ (v i))
theorem rename_sub (r:Ren L C D) (σ:Sub L D E) (x:Term L C s) :
    (x.rename r).sub σ = x.sub (fun s i=>σ s (r s i)) := by
  induction x with
  | var => rfl
  | fn f v ih => simp only [rename,sub,ih]
theorem sub_rename (σ:Sub L C D) (r:Ren L D E) (x:Term L C s) :
    (x.sub σ).rename r = x.sub (fun s i=>(σ s i).rename r) := by
  induction x with
  | var => rfl
  | fn f v ih => simp only [rename,sub,ih]
theorem eval_rename (M:Model L) (ρ:Assignment M D) (r:Ren L C D) (x:Term L C s) :
    term M ρ (x.rename r)=term M (fun {_} i=>ρ (r _ i)) x := by
  induction x with
  | var => rfl
  | fn f v ih => simp only [rename,term,ih]
end Term

namespace Sub
def ids : Sub L C C := fun _ i=>.var i
def wk (s:L.sort) : Sub L C (s::C) := fun _ i=>.var (.there i)
def lift (σ:Sub L C D) (s:L.sort) : Sub L (s::C) (s::D)
  | _, .here => .var .here
  | _, .there i => (σ _ i).rename (fun _ => Var.there)
def put (σ:Sub L C D) (x:Term L D s) : Sub L (s::C) D
  | _, .here => x
  | _, .there i => σ _ i
def single (x:Term L C s) : Sub L (s::C) C := put ids x
def thenS (σ:Sub L C D) (τ:Sub L D E) : Sub L C E :=
  fun s i=>(σ s i).sub τ
def eval (M:Model L) (ρ:Assignment M D) (σ:Sub L C D) : Assignment M C :=
  fun {_} i=>term M ρ (σ _ i)
theorem lift_ids (s:L.sort) : lift (ids (C:=C)) s=ids := by
  funext t i; cases i <;> rfl
theorem lift_then (σ:Sub L C D) (τ:Sub L D E) (s:L.sort) :
    thenS (lift σ s) (lift τ s)=lift (thenS σ τ) s := by
  funext t i
  cases i with
  | here => rfl
  | there i =>
    unfold thenS; simp only [lift,Term.rename_sub,Term.sub_rename]
theorem eval_lift (M:Model L) (ρ:Assignment M D) (σ:Sub L C D) (x:M.value s) :
    @eval L (s::C) _ M (extend ρ x) (lift σ s) = @extend L M C s (eval M ρ σ) x := by
  funext t i; cases i with
  | here => rfl
  | there i => exact Term.eval_rename M (extend ρ x) (fun _=>Var.there) (σ _ i)
theorem eval_single (M:Model L) (ρ:Assignment M C) (x:Term L C s) :
    @eval L (s::C) _ M ρ (single x) = @extend L M C s ρ (term M ρ x) := by
  funext t i; cases i <;> rfl
theorem eval_wk (M:Model L) (ρ:Assignment M C) (x:M.value s) :
    @eval L C _ M (extend ρ x) (wk s) = @ρ := rfl
end Sub
namespace Term
theorem sub_ids (x:Term L C s) : x.sub Sub.ids=x := by
  induction x with
  | var => rfl
  | fn f v ih => simp only [sub,ih]
theorem sub_sub (σ:Sub L C D) (τ:Sub L D E) (x:Term L C s) :
    (x.sub σ).sub τ=x.sub (Sub.thenS σ τ) := by
  induction x with
  | var => rfl
  | fn f v ih => simp only [sub,ih]
theorem eval_sub (M:Model L) (ρ:Assignment M D) (σ:Sub L C D) (x:Term L C s) :
    term M ρ (x.sub σ)=term M (Sub.eval M ρ σ) x := by
  induction x with
  | var => rfl
  | fn f v ih => simp only [sub,term,ih]
end Term
namespace Formula
def sub {C D:List L.sort} (σ:Sub L C D) : Formula L C → Formula L D
  | .bot => .bot
  | .eq a b => .eq (a.sub σ) (b.sub σ)
  | .rel p xs => .rel p (fun i=>(xs i).sub σ)
  | .imp p q => .imp (sub σ p) (sub σ q)
  | .all s p => .all s (sub (Sub.lift σ s) p)
def inst (p:Formula L (s::C)) (x:Term L C s) := p.sub (Sub.single x)
def weaken (s:L.sort) (p:Formula L C) := p.sub (Sub.wk s)
theorem sub_ids (p:Formula L C) : p.sub Sub.ids=p := by
  induction p <;> simp only [sub,Term.sub_ids,Sub.lift_ids, *]
theorem sub_sub (σ:Sub L C D) (τ:Sub L D E) (p:Formula L C) :
    (p.sub σ).sub τ=p.sub (Sub.thenS σ τ) := by
  induction p generalizing D E <;> simp only [sub,Term.sub_sub,Sub.lift_then, *]
theorem holds_sub (M:Model L) (ρ:Assignment M D) (σ:Sub L C D) (p:Formula L C) :
    holds M ρ (p.sub σ) ↔ holds M (Sub.eval M ρ σ) p := by
  induction p generalizing D with
  | bot => rfl
  | eq | rel => simp only [sub,holds,Term.eval_sub]
  | imp p q hp hq => simp only [sub,holds,hp,hq]
  | all s p ih =>
    simp only [sub,holds]
    exact forall_congr' fun x => (ih (extend ρ x) (Sub.lift σ s)).trans (by rw [Sub.eval_lift])
theorem holds_inst (M:Model L) (ρ:Assignment M C) (p:Formula L (s::C)) (x:Term L C s) :
    holds M ρ (p.inst x) ↔ holds M (extend ρ (term M ρ x)) p := by
  rw [inst,holds_sub,Sub.eval_single]
theorem holds_weaken (M:Model L) (ρ:Assignment M C) (p:Formula L C) (x:M.value s) :
    holds M (extend ρ x) (weaken s p) ↔ holds M ρ p := holds_sub M _ _ _

theorem lift_inst (σ:Sub L C D) (x:Term L D s) (p:Formula L (s::C)) :
    (p.sub (Sub.lift σ s)).inst x=p.sub (Sub.put σ x) := by
  rw [inst,sub_sub]
  congr 1
  funext t i
  cases i with
  | here => rfl
  | there i =>
    unfold Sub.thenS
    simp only [Sub.lift,Term.rename_sub,Sub.put]
    exact Term.sub_ids _
theorem fresh_inst (p:Formula L (s::C)) :
    (p.sub (Sub.lift (Sub.wk s) s)).inst (.var .here) = p := by
  rw [lift_inst]
  have e : Sub.put (Sub.wk (C:=C) s) (.var .here) = Sub.ids := by
    funext t i; cases i <;> rfl
  rw [e,sub_ids]
theorem weaken_inst (p:Formula L (s::C)) (x:Term L C s) :
    (p.sub (Sub.lift (Sub.wk t) s)).inst (x.sub (Sub.wk t)) = (p.inst x).weaken t := by
  rw [lift_inst,weaken,inst,sub_sub]
  congr 1
  funext t i; cases i <;> rfl

def emptySub (C:List L.sort) : Sub L [] C := fun _ i=>nomatch i
def closed (C:List L.sort) (p:Formula L []) : Formula L C :=
  p.sub (emptySub C)
theorem closed_nil (p:Formula L []) : p.closed []=p := by
  unfold closed
  have eq : emptySub (L:=L) [] = Sub.ids := by
    funext s i; exact nomatch i
  rw [eq,sub_ids]
theorem closed_cons (p:Formula L []) (s:L.sort) :
    p.closed (s::C) = (p.closed C).weaken s := by
  unfold closed weaken; rw [sub_sub]; congr 1; funext a i; exact nomatch i
@[simp] theorem holds_closed (M:Model L) (ρ:Assignment M C) (p:Formula L []) :
    holds M ρ (p.closed C) ↔ holds M (empty M) p := by
  unfold closed; rw [holds_sub]
  have h : @Sub.eval L [] C M ρ (emptySub C)=@empty L M := by
    funext s i; exact nomatch i
  rw [h]
end Formula
end MST.FOL
