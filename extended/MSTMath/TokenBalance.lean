import MSTMath.WaitingNormalization
import Mathlib.Data.Multiset.Bind
noncomputable section
namespace MST.Diagrams.Free
universe u v
set_option autoImplicit false
variable {A R T : Type u} {S : Ports.Signature A R} {le : T → T → Prop}
variable {lr : ∀ t,le t t} {lt : ∀ {s t u},le s t→le t u→le s u}
local notation "B" => Box S lr lt
local notation "H" => Hom S lr lt
local notation "O" => ops S lr lt
local notation "L" => laws S lr lt
local notation "𝟙" => Box.one (S:=S) (lr:=lr) (lt:=lt)
local notation "χ" => Box.swap (S:=S) (lr:=lr) (lt:=lt)
local infixr:55 " ≫ " => Box.seq
local infixr:65 " ⊗ " => Box.par

open Route
variable {X : Type v} {d:X → A × T}
variable {x y z r t : List X} {f g k i j : Box S lr lt}
variable {m n : Mark R T X} {v w : Bag R T X}

local notation "E" => Box.atom (S:=S) (lr:=lr) (lt:=lt)
local notation "W" => Box.pause (S:=S) (lr:=lr) (lt:=lt)


namespace Schedule
def issued (v:Bag R T X) : Multiset X := v.bind (fun m=>m.outs)
def used (v:Bag R T X) : Multiset X := v.bind (fun m=>m.ins)
def Fresh (y:List X) (v:Bag R T X) : Prop := ((y:Multiset X) + used v).Nodup
@[simp] theorem issued_next (m:Mark R T X) (v:Bag R T X) :
    issued (m ::ₘ v) = ↑m.outs + issued v := Multiset.cons_bind ..
@[simp] theorem used_next (m:Mark R T X) (v:Bag R T X) :
    used (m ::ₘ v) = ↑m.ins + used v := Multiset.cons_bind ..
theorem balance (p:Schedule d x y v f) :
    (x:Multiset X) + issued v = (y:Multiset X) + used v := by
  induction p with
  | done u => simp [issued,used,Multiset.coe_eq_coe.2 u.perm]
  | @next x r y m f i k v u a p ih =>
    rw [Multiset.coe_eq_coe.2 u.perm,←Multiset.coe_add,issued_next,used_next]
    rw [←Multiset.coe_add] at ih
    calc
      _ = ↑m.ins + ((↑m.outs + (r:Multiset X)) + issued v) := by ac_rfl
      _ = _ := by rw [ih]; ac_rfl
theorem input_nodup (p:Schedule d x y v f) (c:Fresh y v) : x.Nodup := by
  unfold Fresh at c; rw [←p.balance] at c
  exact Multiset.coe_nodup.1 (Multiset.nodup_add.1 c).1
theorem Fresh.tail (c:Fresh y (m ::ₘ v)) : Fresh y v := by
  unfold Fresh at *
  rw [used_next,add_left_comm] at c; exact (Multiset.nodup_add.1 c).2.1
theorem Fresh.separate (c:Fresh y (m ::ₘ n ::ₘ v)) :
    ((m.ins:Multiset X)+(n.ins:Multiset X)).Nodup := by
  unfold Fresh at c; rw [used_next,used_next,←add_assoc (m.ins:Multiset X)] at c
  exact (Multiset.nodup_add.1 (Multiset.nodup_add.1 c).2.1).1

/-- Orthogonal decompositions of a frontier around two pending events.
The two ordered input blocks are independent; the remaining spectators
are chosen only here, and can be empty. -/
theorem rectangle (p:(x++r).Perm (y++t)) (h:((x:Multiset X)+↑y).Nodup) :
    ∃ s, r.Perm (y++s) ∧ t.Perm (x++s) := by
  obtain ⟨_,ny,hxy⟩ := Multiset.nodup_add.1 h
  have sub : (y:Multiset X) ≤ ↑r := by
    refine (Multiset.le_iff_subset ny).2 (Multiset.coe_subset.2 ?_)
    intro i hi
    have h' := p.mem_iff.2 (List.mem_append_left t hi)
    exact (List.mem_append.1 h').resolve_left (fun hx=>Multiset.disjoint_left.1 hxy hx hi)
  obtain ⟨z,hz⟩ := exists_add_of_le sub
  refine ⟨z.toList,Multiset.coe_eq_coe.1 ?_,Multiset.coe_eq_coe.1 ?_⟩
  · rw [←Multiset.coe_add,Multiset.coe_toList,hz]
  · have w := Multiset.coe_eq_coe.2 p
    rw [←Multiset.coe_add,←Multiset.coe_add,hz,add_left_comm] at w
    rw [←Multiset.coe_add,Multiset.coe_toList]; exact (add_left_cancel w).symm
end Schedule
end MST.Diagrams.Free
