import MSTMath.Homology
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod


noncomputable section
namespace MST.Chains
variable {X Y Z : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
def relGrp (K : Finset X → Prop) (k : Nat) : AddSubgroup (cycles K k) where
  carrier := {x | x.val ∈ (stock K (k+1)).map boundary}
  zero_mem' := by
    change ((0 : cycles K k) : Space X) ∈ (stock K (k+1)).map boundary
    rw [Submodule.coe_zero]; exact Submodule.zero_mem _
  add_mem' := by
    intro x y hx hy
    change ((x+y : cycles K k) : Space X) ∈ (stock K (k+1)).map boundary
    rw [Submodule.coe_add]; exact Submodule.add_mem _ hx hy
  neg_mem' := by
    intro x hx
    change ((-x : cycles K k) : Space X) ∈ (stock K (k+1)).map boundary
    rw [Submodule.coe_neg]; exact Submodule.neg_mem _ hx

/-- Quotient cycles by additive boundaries with their characteristic-two module structure. -/
abbrev vectorH (K : Finset X → Prop) (k : Nat) := ↥(cycles K k) ⧸ (relGrp K k)
instance module_vectorH (K : Finset X → Prop) (k : Nat) : Module F2 (vectorH K k) :=
  QuotientAddGroup.zmodModule (fun x => by
    have hh : 2 • x = 0 := by apply Subtype.ext; change (2:ℕ) • x.val = 0; rw [two_nsmul,cancel]
    rw [hh]; exact (relGrp K k).zero_mem)

def classEquiv (K : Finset X → Prop) (k : Nat) : H K k ≃ vectorH K k :=
  Quotient.congrRight (r:=homologous K k) (r':=QuotientAddGroup.leftRel (relGrp K k)) (fun x y => by
    rw [QuotientAddGroup.leftRel_apply]
    change (x.val-y.val ∈ (stock K (k+1)).map boundary) ↔ ((-x+y : cycles K k) : Space X) ∈ (stock K (k+1)).map boundary
    rw [Submodule.coe_add,Submodule.coe_neg]
    rw [← Submodule.neg_mem_iff (p:=(stock K (k+1)).map boundary) (x:= -x.val+y.val)]
    simp [sub_eq_add_neg,add_comm])

instance finite_vectorH [Fintype X] (K : Finset X → Prop) (k : Nat) :
    FiniteDimensional F2 (vectorH K k) := by
  classical
  letI : Finite (Space X) := Finite.of_injective (fun c : Space X => (c : Finset X → F2)) DFunLike.coe_injective
  letI : Finite (vectorH K k) := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective (relGrp K k))
  exact Module.Finite.of_finite

def onH (K : Finset X → Prop) (K' : Finset Y → Prop) (f : X → Y)
    (hs : ∀ s, K s → K' (s.image f)) (k : Nat) : vectorH K k →ₗ[F2] vectorH K' k :=
  AddMonoidHom.toZModLinearMap 2
  { toFun := fun y => (classEquiv K' k) (homMap K K' f hs k ((classEquiv K k).symm y))
    map_zero' := by
      change QuotientAddGroup.mk (cycleMap K K' f hs k 0) = _
      rw [map_zero]; rfl
    map_add' := fun x y => by
      induction x using QuotientAddGroup.induction_on with
      | _ x =>
        induction y using QuotientAddGroup.induction_on with
        | _ y =>
          change QuotientAddGroup.mk (cycleMap K K' f hs k (x+y)) = _
          rw [map_add]; rfl }

theorem onH_id (K : Finset X → Prop) (k : Nat) : onH K K id (fun s h => by simpa using h) k = LinearMap.id := by
  ext x
  change classEquiv K k (homMap K K id _ k ((classEquiv K k).symm x)) = x
  simp only [H_identity,Equiv.apply_symm_apply]

theorem onH_comp (K : Finset X → Prop) (K' : Finset Y → Prop) (K'' : Finset Z → Prop)
    (f : X → Y) (g : Y → Z) (hf : ∀ s, K s → K' (s.image f)) (hg : ∀ s, K' s → K'' (s.image g))
    (k : Nat) : onH K K'' (g ∘ f) (fun s h => by simpa [Finset.image_image] using hg _ (hf s h)) k =
      (onH K' K'' g hg k).comp (onH K K' f hf k) := by
  ext x; change classEquiv K'' k (homMap _ _ _ _ _ _) = classEquiv K'' k (homMap _ _ _ _ _ ((classEquiv K' k).symm (classEquiv K' k _)))
  rw [Equiv.symm_apply_apply]; congr 1; apply H_compose

end MST.Chains

