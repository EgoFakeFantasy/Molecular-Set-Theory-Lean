import MST.Kan
import MST.Population

/-! A coend with two parallel arrows and genuinely nontrivial identifications. -/
namespace MST.Parallel
open Coend

abbrev H : Bool → Bool → Type
 | false,false => Unit
 | true,true => Unit
 | false,true => Bool
 | true,false => Empty

def comp : {a b c : Bool} → H a b → H b c → H a c
 | false,false,_,_,g => g
 | true,true,_,_,g => g
 | false,true,true,f,_ => f
 | false,true,false,_,g => nomatch g
 | true,false,_,f,_ => nomatch f

abbrev C : Cat Bool where
  Hom := H
  id a := match a with | true => () | false => ()
  comp := comp
  id_comp := by intro a b f; cases a <;> rfl
  comp_id := by intro a b f; cases a <;> cases b <;> cases f <;> rfl
  assoc := by
    intro a b c d f g h
    cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;> cases h <;> rfl

abbrev X : Bool → Type | false => Bool | true => Option Bool

def action : {a b : Bool} → H a b → X a → X b
 | false,false,_ => id
 | true,true,_ => id
 | false,true,false => fun i => some i
 | false,true,true => fun i => if i then none else some true
 | true,false,f => nomatch f

abbrev Q : Act C where
  carrier := X
  map := action
  map_id := by intro a x; cases a <;> rfl
  map_comp := by
    intro a b c f g x
    cases a <;> cases b <;> cases c <;> cases f <;> cases g <;> rfl

abbrev pt : Pre C where
  obj _ := Unit
  pull _ := id
  pull_id _ _ := rfl
  pull_comp _ _ _ := rfl

def y0 : Iso (L Q (Yoneda.y C false)) Bool := repIso Q false
def y1 : Iso (L Q (Yoneda.y C true)) (Option Bool) := repIso Q true

theorem parallel_action (i : Bool) (x : Bool) :
    y1.toFun (map Q _ (Yoneda.arrow C (a:=false) (b:=true) i) (y0.invFun x)) =
      (if i then (if x then none else some true) else some x) := by
  rw [show y1.toFun = eval Q true from rfl, rep_natural]
  cases i <;> rfl

def anchor := elt Q pt true () (some true)

theorem terminal (x : L Q pt) : x = anchor := by
  have u (i : Bool) := slide Q pt (a:=false) (b:=true) false () i
  have v (i : Bool) := slide Q pt (a:=false) (b:=true) true () i
  induction x using Quot.inductionOn with
  | _ w =>
    rcases w with ⟨a,p,z⟩
    cases p
    cases a
    · cases z
      · exact v false
      · exact u true
    · cases z with
      | none => exact (v true).symm.trans (u true)
      | some i =>
        cases i
        · exact (u false).symm.trans (v false)
        · rfl

def ptIso : Iso (L Q pt) Unit := ⟨fun _ => (), fun _ => anchor, fun x => (terminal x).symm, fun _ => rfl⟩

instance (a b : Bool) : DecidableEq (H a b) := by
  cases a <;> cases b <;> exact inferInstanceAs (DecidableEq _)
instance (a : Bool) : DecidableEq (X a) := by
  cases a <;> exact inferInstanceAs (DecidableEq _)

abbrev CellY (b : Bool) := (a : Bool) × (H a b × X a)
abbrev CellP := (a : Bool) × (Unit × X a)

def zeroCount : Population.Capacity (CellY false) 2 where
  slots := [⟨false,(),false⟩,⟨false,(),true⟩]
  distinct := by decide
  length := rfl
  complete := by
    rintro ⟨a,h,z⟩; cases a <;> cases h <;> cases z <;> simp

def oneCount : Population.Capacity (CellY true) 7 where
  slots := [⟨false,false,false⟩,⟨false,false,true⟩,⟨false,true,false⟩,⟨false,true,true⟩,
    ⟨true,(),some false⟩,⟨true,(),some true⟩,⟨true,(),none⟩]
  distinct := by decide
  length := rfl
  complete := by
    rintro ⟨a,h,z⟩
    cases a
    · cases h <;> cases z <;> simp
    · cases z with
      | none => simp
      | some x => cases x <;> simp

def pointCount : Population.Capacity CellP 5 where
  slots := [⟨false,(),false⟩,⟨false,(),true⟩,⟨true,(),some false⟩,⟨true,(),some true⟩,⟨true,(),none⟩]
  distinct := by decide
  length := rfl
  complete := by
    rintro ⟨a,h,z⟩
    cases a
    · cases z <;> simp
    · cases z with
      | none => simp
      | some x => cases x <;> simp

end MST.Parallel
