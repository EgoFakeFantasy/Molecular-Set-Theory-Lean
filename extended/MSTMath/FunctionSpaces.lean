import MSTMath.FiniteCapacity
import MSTMath.StochasticWords

/-! Structural details for the finite functional-closure example and
the category of rectangular stochastic matrices. -/
namespace MST.Loop

variable {X Y Z X' Y' Z' : Type*}
def evaluate (p : (X → Y) × X) := p.1 p.2

/-- Finite instances of this bijection are the exponentials in FinSet. -/
def exponential (X Y Z : Type*) : Iso (Z × X → Y) (Z → X → Y) where
  toFun f z x := f (z,x)
  invFun g p := evaluate (g p.1,p.2)
  leftInv _ := rfl
  rightInv _ := rfl

theorem uniqueness (f : Z × X → Y) (g : Z → X → Y) :
    (∀ z x, evaluate (g z,x) = f (z,x)) ↔ g = (exponential X Y Z).toFun f :=
  ⟨fun h => funext (fun z => funext (h z)), by rintro rfl _ _; rfl⟩

theorem exp_natural (f : Z × X → Y) (u : Z' → Z) (v : X' → X) (w : Y → Y') :
    (exponential X' Y' Z').toFun (fun p => w (f (u p.1,v p.2))) =
      fun z x => w ((exponential X Y Z).toFun f (u z) (v x)) := rfl

theorem concrete :
    evaluate (phi,false) = id ∧ evaluate (phi,true) = Bool.not ∧
    phi false ≠ phi true ∧ evaluate (beta,id) = phi ∧
    (∀ r, (beta ∘ gamma) ((beta ∘ gamma) r) = (beta ∘ gamma) r) ∧
    (∀ f, (beta ∘ gamma) (beta f) = beta f) :=
  ⟨rfl,rfl,by intro h; exact Bool.noConfusion (congrFun h false),rfl,fun _ => rfl,fun _ => rfl⟩

theorem strictly_more [Fintype X] [Fintype Y] [DecidableEq Y]
    (h : 1 < Fintype.card X) (k : 1 < Fintype.card Y) :
    Fintype.card X < Fintype.card (Y → X) := by
  rw [Fintype.card_fun]
  simpa only [pow_one] using Nat.pow_lt_pow_right h k

theorem no_global_inverse [Fintype X] [Fintype Y]
    (h : 1 < Fintype.card X) (k : 1 < Fintype.card Y) :
    ¬ Nonempty (Iso X (Y → X)) := by
  classical
  rintro ⟨f⟩
  exact (strictly_more h k).ne (Fintype.card_congr (CapacityAudit.asEquiv f))
end MST.Loop

noncomputable section
namespace MST.Markov
universe u
structure StateList where
  space : Type u
  finite : Fintype space
  eq : DecidableEq space

attribute [local instance] StateList.finite StateList.eq

abbrev Kernel (A B : StateList) := {P : Matrix A.space B.space ℝ // Stochastic P}

def kernels : Cat StateList.{u} where
  Hom := Kernel
  id _ := ⟨1,stochastic_id⟩
  comp p q := ⟨p.val*q.val,stochastic_comp _ _ p.2 q.2⟩
  id_comp _ := Subtype.ext (Matrix.one_mul _)
  comp_id _ := Subtype.ext (Matrix.mul_one _)
  assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _)

def distributions : Act kernels.{u} where
  carrier A := Distribution A.space
  map p := step p.val p.2
  map_id _ x := step_id _ x
  map_comp p q x := (step_comp _ _ p.2 q.2 _ x).symm

end MST.Markov
end
