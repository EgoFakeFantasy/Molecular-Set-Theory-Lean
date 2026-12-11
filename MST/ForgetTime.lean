import MST.DirectWait

/-! Forgetting clocks as an actual functor. The target is the same
presentation on a one-point clock, where every wait is an identity. -/
noncomputable section
namespace MST.Diagrams.Timeless
open MST.Diagrams.Free
universe u
variable {A R T : Type u} {S : Ports.Signature A R} {le : T → T → Prop}
variable {a b c d : Word A T}
abbrev Tick := PUnit.{u+1}
abbrev trivialClock (_ _ : Tick.{u}) : Prop := True
theorem rr (t : Tick.{u}) : trivialClock t t := True.intro
theorem tt {s t u : Tick.{u}} (_ : trivialClock s t) (_ : trivialClock t u) :
    trivialClock s u := True.intro

def bare (a : Word A T) : Word A Tick := a.map (fun x => (x.1,PUnit.unit))

@[simp] theorem bare_nil : bare ([] : Word A T) = [] := rfl
@[simp] theorem bare_append (a b : Word A T) : bare (a++b) = bare a ++ bare b :=
  List.map_append
@[simp] theorem bare_date (t : T) (x : List A) : bare (atDate t x) = atDate PUnit.unit x := by
  simp [bare,atDate,List.map_map,Function.comp_def]
@[simp] theorem bare_unit (a : Word A Tick) : bare a = a := by
  induction a with
  | nil => rfl
  | cons x xs ih => exact congrArg (x::·) ih

local notation "B" => Box S rr tt
local notation "H" => Hom S rr tt
local notation "𝟙" => Box.one (S:=S) (lr:=rr) (lt:=tt)
local notation "χ" => Box.swap (S:=S) (lr:=rr) (lt:=tt)
local infixr:55 " ≫ " => Box.seq
local infixr:65 " ⊗ " => Box.par

def strip : {a b : Word A T} → Term S le a b → B
  | _,_,.id w => 𝟙 (bare w)
  | _,_,.event r _ => Box.atom r PUnit.unit
  | _,_,.wait s _ => 𝟙 [(s,PUnit.unit)]
  | _,_,.exchange w z => χ (bare w) (bare z)
  | _,_,.par p q => strip p ⊗ strip q
  | _,_,.seq p q => strip p ≫ strip q

theorem ends (p : Term S le a b) : (strip p).src = bare a ∧ (strip p).dst = bare b := by
  induction p with
  | id => exact ⟨rfl,rfl⟩
  | event => simp [strip,Box.atom]
  | wait => exact ⟨rfl,rfl⟩
  | exchange => simp [strip]
  | par p q i j => simp [strip,i,j]
  | seq p q i j =>
    have e := i.2.trans j.1.symm
    exact ⟨(Box.src_seq e).trans i.1,(Box.dst_seq e).trans j.2⟩

@[simp] theorem strip_change (l : a=c) (r : b=d) (p : Term S le a b) :
    strip (changeEnds l r p) = strip p := by cases l; cases r; rfl

variable {lr : ∀ t, le t t} {lt : ∀ {s t u}, le s t → le t u → le s u}

theorem respects {p q : Term S le a b} (h : Eqn lr lt p q) : strip p = strip q := by
  induction h with
  | refl => rfl
  | sym _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | seq _ _ i j => simp only [strip,i,j]
  | par _ _ i j => simp only [strip,i,j]
  | assoc f g k =>
    exact Box.assoc ((ends f).2.trans (ends g).1.symm)
      ((ends g).2.trans (ends k).1.symm)
  | left f => exact Box.left (ends f).1.symm
  | right f => exact Box.right (ends f).2
  | par_assoc f g k => rw [strip_change]; exact Box.par_assoc _ _ _
  | par_left f => exact Box.par_left _
  | par_right f => rw [strip_change]; exact Box.par_right _
  | par_id => simp [strip]
  | interchange f g p q =>
    exact Box.interchange ((ends f).2.trans (ends g).1.symm)
      ((ends p).2.trans (ends q).1.symm)
  | natural f g =>
    have k := Box.natural (strip f) (strip g)
    rw [(ends f).1,(ends g).1,(ends f).2,(ends g).2] at k
    exact k
  | invol => simp [strip,Box.invol]
  | unit_left | unit_right => simp [strip]
  | hex => simp [strip,Box.hex]
  | W0 => rfl
  | W1 s _ _ => exact Box.left (f:=𝟙 [(s,PUnit.unit)]) rfl

def erase (f : Hom S lr lt a b) : H (bare a) (bare b) :=
  Quotient.liftOn f (fun p => reends H (ends p).1 (ends p).2 (strip p).arrow)
    (by
      intro p q e
      apply Box.wrap_eq
      rw [Box.cast_eq,Box.cast_eq]
      exact respects (lr:=lr) (lt:=lt) e)

@[simp] theorem erase_quote (p : Term S le a b) :
    Box.wrap (erase (quote S lr lt p)) = strip p :=
  Box.cast_eq (ends p).1 (ends p).2

theorem erase_id (a : Word A T) :
    erase ((ops S lr lt).idn a) = (ops S rr tt).idn (bare a) :=
  Box.wrap_eq (erase_quote (.id a))

theorem erase_comp (x : Hom S lr lt a b) (y : Hom S lr lt b c) :
    erase ((ops S lr lt).comp x y) =
      (ops S rr tt).comp (erase x) (erase y) := by
  apply Box.wrap_eq
  induction x using Quotient.inductionOn with | h x =>
  induction y using Quotient.inductionOn with | h y =>
  change Box.wrap (erase (quote S lr lt (.seq x y))) = Box.wrap
    ((ops S rr tt).comp (erase (quote S lr lt x)) (erase (quote S lr lt y)))
  rw [←Box.of_seq,erase_quote,erase_quote,erase_quote]
  rfl

theorem erase_wait (s : A) {u v : T} (h : le u v) :
    erase ((ops S lr lt).wait s h) = (ops S rr tt).idn [(s,PUnit.unit)] :=
  Box.wrap_eq (erase_quote (.wait s h))

theorem erase_par (x : Hom S lr lt a b) (y : Hom S lr lt c d) :
    Box.wrap (erase ((ops S lr lt).tens x y)) =
      Box.wrap ((ops S rr tt).tens (erase x) (erase y)) := by
  induction x using Quotient.inductionOn with | h x =>
  induction y using Quotient.inductionOn with | h y =>
  change Box.wrap (erase (quote S lr lt (.par x y))) = Box.wrap
    ((ops S rr tt).tens (erase (quote S lr lt x)) (erase (quote S lr lt y)))
  rw [←Box.of_par,erase_quote,erase_quote,erase_quote]
  rfl

theorem strip_unit {v w : Word A Tick} (p : Term S trivialClock v w) :
    strip p = Box.wrap (quote S rr tt p) := by
  induction p with
  | id w => rw [strip,bare_unit]; rfl
  | exchange x y => rw [strip,bare_unit,bare_unit]; rfl
  | event => rfl
  | wait s h => exact (Box.zero_wait s PUnit.unit).symm
  | par p q i j => rw [strip,i,j]; rfl
  | seq p q i j => rw [strip,i,j,Box.of_seq]; rfl

def hold {s t : T} (h : le s t) : (w : List A) →
    Term S le (atDate s w) (atDate t w)
  | [] => .id []
  | a::w => .par (.wait a h) (hold h w)

theorem strip_hold {s t : T} (h : le s t) (w : List A) :
    strip (hold (S:=S) h w) = 𝟙 (atDate PUnit.unit w) := by
  induction w with
  | nil => rfl
  | cons a w i =>
    change (𝟙 [(a,PUnit.unit)] ⊗ strip (hold h w)) = _
    rw [i,Box.par_one]; rfl

theorem hold_empty {s t : T} (h : le s t) (w : List A) (f : R → T → Bool) :
    count f (hold (S:=S) h w) = 0 := by
  induction w with
  | nil => rfl
  | cons a w i =>
    change 0 + count f (hold (S:=S) h w) = 0
    rw [i]

def single (r : R) {s t u : T} (h : le s t) (j : le t u) :
    Term S le (atDate s (S.inputs r)) (atDate u (S.outputs r)) :=
  .seq (hold h _) (.seq (.event r t) (hold j _))

theorem strip_single (r : R) {s t u : T} (h : le s t) (j : le t u) :
    strip (single (S:=S) r h j) = Box.atom r PUnit.unit := by
  rw [single,strip,strip_hold,strip,strip_hold,strip]
  rw [Box.right (a:=atDate PUnit.unit (S.outputs r)) (f:=Box.atom r PUnit.unit) rfl]
  exact Box.left rfl

/-- At any two admissible distinct times one and the same channel gives
different arrows with common endpoints but identical erased arrow. -/
theorem not_faithful (S : Ports.Signature A R) (r : R) {s t t' u : T}
    (h : le s t) (j : le t u) (h' : le s t') (j' : le t' u) (ne : t ≠ t') :
    ¬ Function.Injective (erase (S:=S) (lr:=lr) (lt:=lt)
      (a:=atDate s (S.inputs r)) (b:=atDate u (S.outputs r))) := by
  classical
  intro i
  have hi : erase (quote S lr lt (single r h j)) = erase (quote S lr lt (single r h' j')) := by
    apply Box.wrap_eq
    rw [erase_quote,erase_quote,strip_single,strip_single]
  have c := count_invariant (fun _ z => decide (t=z)) ((quote_eq S lr lt).1 (i hi))
  simp [single,count,hold_empty,ne] at c
end MST.Diagrams.Timeless
end
