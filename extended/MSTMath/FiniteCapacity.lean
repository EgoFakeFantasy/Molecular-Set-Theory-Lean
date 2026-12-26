import MST
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace MST.CapacityAudit
noncomputable def asEquiv {A : Type*} {B : Type*} (h : MST.Iso A B) : A ≃ B :=
  ⟨h.toFun,h.invFun,h.leftInv,h.rightInv⟩

variable {A : Type*} {B : Type*}
theorem capacity_card [Fintype A] {n : Nat} (c : Population.Capacity A n) :
    Fintype.card A = n := by
  classical
  have hu : c.slots.toFinset = Finset.univ := Finset.eq_univ_of_forall
    (fun a => List.mem_toFinset.mpr (c.complete a))
  calc Fintype.card A = c.slots.toFinset.card := by rw [hu]; rfl
       _ = c.slots.length := List.toFinset_card_of_nodup c.distinct
       _ = n := c.length

theorem population_card [Fintype A] [Fintype B] {n : Nat} (c : Population.Capacity A n)
    (P : Population A B) : Fintype.card B = 2^n := by
  classical
  calc Fintype.card B = Fintype.card (Set A) :=
        Fintype.card_congr ((asEquiv (P.M1 c)).trans Set.memEquiv.symm)
       _ = _ := by rw [Fintype.card_set,capacity_card c]

theorem selector_card [Fintype A] [Fintype (Selector A)] :
    Fintype.card (Selector A) = 2^(Fintype.card A) := by
  classical
  calc Fintype.card (Selector A) = Fintype.card (Set A) :=
        Fintype.card_congr ((asEquiv Selector.S1).symm.trans Set.memEquiv.symm)
       _ = _ := Fintype.card_set

theorem mr_cards : Fintype.card MST.Loop.F = 4 ∧ Fintype.card MST.Loop.R = 16 ∧
    Fintype.card MST.Loop.G = 65536 := by
  simp [MST.Loop.F,MST.Loop.R,MST.Loop.G]

/-- The same state C occurs in all sentences. Its members have real, distinct identity slots. -/
def Size (C : Set A) (k : Nat) := ∃ f : Fin k → A, Function.Injective f ∧ ∀ i, f i ∈ C

theorem size_finite (l : List Nat) :
    ∃ n : Nat, 0 < n ∧ ∀ k ∈ l, Size (Set.univ : Set (Fin n)) k := by
  obtain ⟨n,hn,hh⟩ := MST.FiniteSemantics.size_finitely_sat l
  exact ⟨n,hn,fun k hk => ⟨Fin.castLE (hh k hk), Fin.castLE_injective _,fun _ => Set.mem_univ _⟩⟩

theorem size_impossible [Fintype A] (C : Set A) : ¬∀ k, Size C k := by
  intro h
  obtain ⟨f,hi,_⟩ := h (Fintype.card A + 1)
  have hh := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin] at hh; omega

theorem size_infinite : ∀ k, Size (Set.univ : Set ℕ) k :=
  fun _ => ⟨Fin.val,Fin.val_injective,fun _ => Set.mem_univ _⟩

/-- The hypothetical proof relation is used only under explicit implications:
soundness for each finite finite-state diagram, finite support, and the alleged
strong completeness on the single inconsistent size theory lead to contradiction. -/
theorem M4a (refutable : (Nat → Prop) → Prop)
    (soundness : ∀ Γ, refutable Γ → ∀ (n : Nat) (C : Set (Fin n)), (∀ k, Γ k → Size C k) → False)
    (finiteUse : ∀ Γ, refutable Γ → ∃ l : List Nat, (∀ k ∈ l, Γ k) ∧ refutable (fun k => k ∈ l))
    (strong : ∀ Γ, (∀ (n : Nat) (C : Set (Fin n)), ¬∀ k, Γ k → Size C k) → refutable Γ) : False := by
  have ht := strong (fun _ => True) (fun _ C h => size_impossible C (fun k => h k trivial))
  obtain ⟨l,_,hr⟩ := finiteUse _ ht
  obtain ⟨n,_,h⟩ := size_finite l
  exact soundness _ hr n Set.univ h

theorem real_fin (l : List Nat) : ∃ e : ℝ, 0 < e ∧ ∀ n ∈ l, (n:ℝ)*e < 1 := by
  obtain ⟨k,_,hk⟩ := MST.FiniteSemantics.size_finitely_sat l
  have hp : (0:ℝ) < k+1 := by positivity
  refine ⟨1/((k:ℝ)+1),one_div_pos.mpr hp,?_⟩
  intro n hn
  have hn' : (n:ℝ) ≤ k := by exact_mod_cast hk n hn
  rw [mul_one_div,div_lt_iff₀ hp]
  linarith

theorem real_not_all : ¬ ∃ e : ℝ, 0 < e ∧ ∀ n : Nat, (n:ℝ)*e < 1 := by
  rintro ⟨e,he,hh⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (1/e)
  exact (not_lt_of_ge ((div_lt_iff₀ he).mp hn).le) (hh n)
end MST.CapacityAudit
