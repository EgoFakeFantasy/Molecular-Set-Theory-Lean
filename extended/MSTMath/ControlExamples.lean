import MSTMath.SeparatingControl
import MSTMath.AffineMinimum
import MSTMath.StochasticWords

namespace MST.Controls
open Matrix MST.Plan MST.Control MST.Markov
abbrev X := Fin 3
def next (s : X) : X := if s = 0 then 1 else 2
def fast (_ : Unit) : Matrix X X ℚ := Matrix.of fun s t => if next s = t then 1 else 0
def stay (_ : Unit) : Matrix X X ℚ := 1
def top (_ : Unit) (s : X) : ℚ := if s = 2 then 1 else 0
def const (_ : Unit) (_ : X) : ℚ := 7/3
def level (_ : Unit) (s : X) : ℚ := s.val
def D (s : X) : X → ℚ := Pi.single s 1
def edges : X → ℚ := fun s => if s=1 then 0 else 1/2

def run (P : Unit → Matrix X X ℚ) (o : Unit → X → ℚ) :=
  solve P o 0 [0,1,2] [()] [()]
def first := run fast top
def second := run fast const
def third := run stay level

#guard (initial fast top 0 [0,1,2] [()]).dim == 2
#guard depth fast top 0 [0,1,2] [()] == 1
#guard first.dim == 3
#guard second.dim == 1
#guard third.dim == 2
#guard verify fast top (exportProof fast top first)
#guard verify fast const (exportProof fast const second)
#guard verify stay level (exportProof stay level third)
#guard distinguish fast top first (D 0) (D 1) == some ([()],())
#guard distinguish fast const second (D 0) (D 2) == none
#guard distinguish stay level third (D 1) edges == none
#guard distinguish stay level third (D 1) (D 2) == some ([],())
#guard !verify fast top { exportProof fast top first with act := fun _ => 0 }
#guard !verify fast top { exportProof fast top first with tag := fun _ => none }

theorem exact_counts :
    (initial fast top 0 [0,1,2] [()]).dim = 2 ∧
    depth fast top 0 [0,1,2] [()] = 1 ∧ first.dim = 3 ∧ second.dim = 1 ∧ third.dim = 2 :=
  by decide +kernel

theorem distinctions :
    distinguish fast top first (D 0) (D 1) = some ([()],()) ∧
    distinguish fast const second (D 0) (D 2) = none ∧
    distinguish stay level third (D 1) edges = none ∧
    distinguish stay level third (D 1) (D 2) = some ([],()) := by decide +kernel

theorem verified_examples :
    verify fast top (exportProof fast top first) = true ∧
    verify fast const (exportProof fast const second) = true ∧
    verify stay level (exportProof stay level third) = true := by decide +kernel

noncomputable section
def v3 (a b c : ℝ) : X → ℝ := fun i => if i=0 then a else if i=1 then b else c
theorem prob (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c=1) :
    (∀ i, 0 ≤ v3 a b c i) ∧ v3 a b c ⬝ᵥ 1 = 1 := by
  constructor
  · intro i; unfold v3; split; exact ha; split; exact hb; exact hc
  · simpa [dotProduct_one,Fin.sum_univ_three,v3] using h

theorem sum (p : Distribution X) : p.val 0 + p.val 1 + p.val 2 = 1 := by
  simpa [dotProduct_one,Fin.sum_univ_three] using p.property.2

def topView (p : Distribution X) := (p.val 2,p.val 1 + p.val 2)
def levelView (p : Distribution X) := p.val 1 + 2*p.val 2
def move (i : Unit) := liftMatrix (fast i)
def hold (_ : Unit) : Matrix X X ℝ := 1

theorem movement (i : Unit) : Stochastic (move i) := by
  constructor
  · intro s t; simp [move,fast,liftMatrix]; split <;> norm_num
  · ext s; simp [move,fast,liftMatrix,mulVec,dotProduct_one,apply_ite]
theorem holding (i : Unit) : Stochastic (hold i) := stochastic_id

theorem triangle (a b : ℝ) : (∃ p, topView p = (a,b)) ↔ 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨p.property.1 _,le_add_of_nonneg_left (p.property.1 _),by linarith [sum p,p.property.1 0]⟩
  · rintro ⟨h,k,t⟩
    refine ⟨⟨v3 (1-b) (b-a) a,prob _ _ _ (by linarith) (by linarith) h (by ring)⟩,?_⟩
    simp [topView,v3]

theorem interval (r : ℝ) : (∃ p, levelView p = r) ↔ 0 ≤ r ∧ r ≤ 2 := by
  constructor
  · rintro ⟨p,rfl⟩
    unfold levelView
    constructor <;> linarith [sum p,p.property.1 0,p.property.1 1,p.property.1 2]
  · rintro ⟨h,k⟩
    refine ⟨⟨v3 (1-r/2) 0 (r/2),prob _ _ _ (by linarith) le_rfl (by linarith) (by ring)⟩,?_⟩
    simp [levelView,v3]; ring

theorem update (p : Distribution X) :
    topView (step _ (movement ()) p) = ((topView p).2,1) := by
  have e := sum p
  simp [topView,step,move,liftMatrix,fast,next,vecMul,dotProduct,Fin.sum_univ_three]
  linarith

theorem top_now (p : Distribution X) (j : Unit) :
    p.val ⬝ᵥ liftColumn (top j) = (topView p).1 := by
  simp [topView,dotProduct,top,liftColumn,apply_ite]

theorem top_kernel (p q : Distribution X) :
    future move movement (fun j => liftColumn (top j)) p q ↔ topView p = topView q := by
  constructor
  · intro h
    have a := h [] ()
    have b := h [()] ()
    rw [after,after,top_now,top_now] at a
    simp only [after,top_now,update] at b
    exact Prod.ext a b
  · intro h
    refine greatest move movement (fun j => liftColumn (top j))
      (fun x y => topView x=topView y) ?_ ?_ h
    · intro x y e j; rw [top_now,top_now,e]
    · intro x y e i; cases i; rw [update,update,e]

theorem sharp_example :
    ((atom (0:X)).val ⬝ᵥ liftColumn (top ())) = 0 ∧
    ((atom (1:X)).val ⬝ᵥ liftColumn (top ())) = 0 ∧
    ((after move movement (atom (0:X)) [()]).val ⬝ᵥ liftColumn (top ())) = 0 ∧
    ((after move movement (atom (1:X)) [()]).val ⬝ᵥ liftColumn (top ())) = 1 := by
  simp only [after,top_now,update]
  simp [topView,atom,show (2:X) ≠ 0 by decide,show (2:X) ≠ 1 by decide]

theorem constant_outputs (p : Distribution X) (w : List Unit) (j : Unit) :
    (after move movement p w).val ⬝ᵥ liftColumn (const j) = 7/3 := by
  have e := sum (after move movement p w)
  norm_num [dotProduct,Fin.sum_univ_three,liftColumn,const]
  linarith

theorem id_action (p : Distribution X) (w : List Unit) : after hold holding p w = p := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih => rw [after,ih]; exact step_id _ _

theorem expect_level (p : Distribution X) (w : List Unit) (j : Unit) :
    (after hold holding p w).val ⬝ᵥ liftColumn (level j) = levelView p := by
  rw [id_action]
  simp [dotProduct,Fin.sum_univ_three,liftColumn,level,levelView,mul_comm]

def center : Distribution X := ⟨v3 0 1 0,prob 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)⟩
def ends : Distribution X := ⟨v3 (1/2) 0 (1/2),prob _ _ _ (by norm_num) le_rfl (by norm_num) (by norm_num)⟩

def probOf (p : Distribution X) (r : ℝ) :=
  ∑ s, if liftColumn (level ()) s = r then p.val s else 0

theorem not_laws :
    future hold holding (fun j => liftColumn (level j)) center ends ∧
    probOf center 1 = 1 ∧ probOf ends 1 = 0 ∧ probOf ends 0 = 1/2 ∧ probOf ends 2 = 1/2 := by
  constructor
  · intro w j
    rw [expect_level,expect_level]
    norm_num [levelView,center,ends,v3]; norm_num [show (2:X) ≠ 0 by decide,show (2:X) ≠ 1 by decide]
  · norm_num [probOf,center,ends,v3,Fin.sum_univ_three,level,liftColumn,show (2:X) ≠ 0 by decide,show (2:X) ≠ 1 by decide]

theorem physical_points :
    ∀ x y : X, future hold holding (fun j => liftColumn (level j)) (atom x) (atom y) → x=y := by
  intro x y h
  have t := h [] ()
  simp [after,atom,Pi.single_apply,dotProduct,liftColumn,level] at t
  exact Fin.ext t
end
end MST.Controls
