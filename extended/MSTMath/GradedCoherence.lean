import MSTMath.GradedRelations
import Mathlib.Data.Fintype.Order
noncomputable section
namespace MST.Graded
open Quantale
variable {V : Type*} [CompleteLattice V] [CommMonoid V] [IsQuantale V]
variable {A B C D A' B' C' : Type*}

theorem on_iso (r : Rel A B V) (e : B ≃ C) :
    compose r (graph e) = fun a c => r a (e.symm c) := by
  classical
  funext a c
  apply le_antisymm
  · apply iSup_le; intro b
    by_cases h : e b = c
    · subst c; simp [graph]
    · simp [graph,h,mul_bot]
  · exact le_iSup_of_le (e.symm c) (by simp [graph])

theorem reversed (e : A ≃ B) :
    compose (graph (V:=V) e) (graph e.symm) = graph id ∧
    compose (graph (V:=V) e.symm) (graph e) = graph id := by
  simp [graph_comp]

theorem tensor_id :
    tensor (graph (V:=V) (id : A → A)) (graph (id : B → B)) = graph id := by
  rw [graph_tensor]; rfl

theorem reassoc_natural (r : Rel A A' V) (s : Rel B B' V) (t : Rel C C' V) :
    compose (tensor (tensor r s) t) (graph (Equiv.prodAssoc A' B' C')) =
    compose (graph (Equiv.prodAssoc A B C)) (tensor r (tensor s t)) := by
  rw [on_iso,on_graph]
  funext x z
  exact mul_assoc _ _ _

theorem swap_natural (r : Rel A A' V) (s : Rel B B' V) :
    compose (tensor r s) (graph (Equiv.prodComm A' B')) =
    compose (graph (Equiv.prodComm A B)) (tensor s r) := by
  rw [on_iso,on_graph]
  funext x z
  exact mul_comm _ _

theorem right_natural (r : Rel A A' V) :
    compose (tensor r (graph (id : Unit → Unit))) (graph (Equiv.prodPUnit A' : A' × Unit ≃ A')) =
    compose (graph (Equiv.prodPUnit A : A × Unit ≃ A)) r := by
  rw [on_iso,on_graph]
  funext x z
  simp [tensor,graph]

theorem left_natural (r : Rel A A' V) :
    compose (tensor (graph (id : Unit → Unit)) r) (graph (Equiv.punitProd A' : Unit × A' ≃ A')) =
    compose (graph (Equiv.punitProd A : Unit × A ≃ A)) r := by
  rw [on_iso,on_graph]
  funext x z
  simp [tensor,graph]

theorem pentagon :
    compose (graph (V:=V) (Equiv.prodAssoc (A × B) C D))
      (graph (Equiv.prodAssoc A B (C × D))) =
    compose (compose (tensor (graph (Equiv.prodAssoc A B C)) (graph (@id D)))
      (graph (Equiv.prodAssoc A (B × C) D)))
      (tensor (graph (@id A)) (graph (Equiv.prodAssoc B C D))) := by
  simp only [graph_tensor,graph_comp]
  rfl

theorem triangle :
    compose (graph (V:=V) (Equiv.prodAssoc A Unit B))
      (tensor (graph (@id A)) (graph (Equiv.punitProd B : Unit × B ≃ B))) =
    tensor (graph (Equiv.prodPUnit A : A × Unit ≃ A)) (graph (@id B)) := by
  simp only [graph_tensor,graph_comp]
  rfl

theorem hexagon :
    compose (compose (graph (V:=V) (Equiv.prodAssoc A B C))
      (graph (Equiv.prodComm A (B×C)))) (graph (Equiv.prodAssoc B C A)) =
    compose (compose (tensor (graph (Equiv.prodComm A B)) (graph (@id C)))
      (graph (Equiv.prodAssoc B A C))) (tensor (graph (@id B)) (graph (Equiv.prodComm A C))) := by
  simp only [graph_tensor,graph_comp]
  rfl

theorem symmetry_squared :
    compose (graph (V:=V) (Equiv.prodComm A B)) (graph (Equiv.prodComm B A)) = graph id := by
  rw [graph_comp]; rfl
end MST.Graded
end

namespace MST.Diamond
abbrev V := Fin 5
def join (x y : V) : V := if x = 0 then y else if y = 0 ∨ x = y then x else 4
def meet (x y : V) : V := if x = 4 then y else if y = 4 ∨ x = y then x else 0

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
theorem bounded_lattice_laws :
    (∀ x, meet x 4 = x ∧ join x 0 = x ∧ meet x 0 = 0 ∧ join x 4 = 4 ∧
      join x x = x ∧ meet x x = x) ∧
    (∀ x y, join x y = join y x ∧ meet x y = meet y x ∧
      meet x (join x y) = x ∧ join x (meet x y) = x) ∧
    (∀ x y z, join (join x y) z = join x (join y z) ∧
      meet (meet x y) z = meet x (meet y z)) := by decide +kernel

def viaOne {X Y : Type} (r : X → Unit → V) (s : Unit → Y → V) (x : X) (y : Y) :=
  meet (r x ()) (s () y)
def viaTwo {X Y : Type} (r : X → Bool → V) (s : Bool → Y → V) (x : X) (y : Y) :=
  join (meet (r x false) (s false y)) (meet (r x true) (s true y))
def R (_ _ : Unit) : V := 1
def S (_ : Unit) (y : Bool) : V := if y then 3 else 2
def T (_ : Bool) (_ : Unit) : V := 4

theorem nonassociative :
    viaOne R (viaTwo S T) () () = 1 ∧ viaTwo (viaOne R S) T () () = 0 ∧
    viaOne R (viaTwo S T) ≠ viaTwo (viaOne R S) T := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  exact (by decide : (1:V) ≠ 0) (congrFun (congrFun h ()) ())
end MST.Diamond

namespace MST.MinGrades
noncomputable section
@[instance_reducible] def monoid (V : Type*) [CompleteLinearOrder V] : CommMonoid V where
  mul := (· ⊓ ·)
  one := ⊤
  mul_assoc := inf_assoc
  one_mul := top_inf_eq
  mul_one := inf_top_eq
  mul_comm := inf_comm

theorem quantale (V : Type*) [CompleteLinearOrder V] :
    letI := monoid V
    IsQuantale V := by
  letI := monoid V
  exact ⟨fun _ _ => inf_sSup_eq,fun _ _ => sSup_inf_eq⟩

/-- The three values are pure grades, encoded by doubled natural labels.
This type alias prevents conflict with multiplication modulo three. -/
def Three := Fin 3
instance : CompleteLinearOrder Three := inferInstanceAs (CompleteLinearOrder (Fin 3))
instance : CommMonoid Three := monoid Three
instance : IsQuantale Three := quantale Three
instance : Fintype Three := inferInstanceAs (Fintype (Fin 3))
def label (v : Three) : Fin 3 := v
theorem grade_laws (a b : Three) :
    label (a*b) = min (label a) (label b) ∧ label 1 = 2 ∧ label ⊥ = 0 := by
  exact ⟨rfl,rfl,rfl⟩
end
end MST.MinGrades
