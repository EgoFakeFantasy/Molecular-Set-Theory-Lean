import MST.Ports
import MST.Schedules
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Relation
namespace MST.Ports.Frame
open MST.IdentityChains
universe u
variable {A R T : Type u} [LinearOrder T] {F : Frame A R T}
def Edge (D : F.Graph (· ≤ ·)) (a b : F.E) : Prop :=
  ∃ j i, D.wire.toFun (.inr ⟨a,j⟩) = .inr ⟨b,i⟩
def precedes (D : F.Graph (· ≤ ·)) := Relation.TransGen (Edge D)
theorem edge_data (D : F.Graph (· ≤ ·)) {a b} (e : Edge D a b) :
    a < b ∧ F.atTime a ≤ F.atTime b := by
  obtain ⟨j,i,h⟩ := e
  have hi := D.order (.inr ⟨a,j⟩); rw [h] at hi
  have ht := D.timed (.inr ⟨a,j⟩); rw [h] at ht
  exact ⟨Nat.lt_of_succ_lt_succ hi,ht⟩
theorem causal_data (D : F.Graph (· ≤ ·)) {a b} (e : precedes D a b) :
    a < b ∧ F.atTime a ≤ F.atTime b := by
  induction e with
  | single h => exact edge_data D h
  | tail _ h ih => exact ⟨ih.1.trans (edge_data D h).1,ih.2.trans (edge_data D h).2⟩

def orderKey (F : Frame A R T) (a b : F.E) :=
  F.atTime a < F.atTime b ∨ (F.atTime a = F.atTime b ∧ a ≤ b)
instance : DecidableRel (orderKey F) := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
instance : IsTrans F.E (orderKey F) := ⟨by
  intro a b c h j; rcases h with h|⟨h,ij⟩ <;> rcases j with j|⟨j,jk⟩
  · exact .inl (h.trans j)
  · exact .inl (j ▸ h)
  · exact .inl (h.symm ▸ j)
  · exact .inr ⟨h.trans j,ij.trans jk⟩⟩
instance : Std.Total (orderKey F) := ⟨by
  intro a b; rcases lt_trichotomy (F.atTime a) (F.atTime b) with h|h|h
  · exact .inl (.inl h)
  · rcases le_total a b with hi|hi
    · exact .inl (.inr ⟨h,hi⟩)
    · exact .inr (.inr ⟨h.symm,hi⟩)
  · exact .inr (.inl h)⟩
instance : Std.Antisymm (orderKey F) := ⟨by
  intro a b h j; rcases h with h|⟨h,ij⟩ <;> rcases j with j|⟨j,ji⟩
  · exact (asymm h j).elim
  · exact (h.ne j.symm).elim
  · exact (j.ne h.symm).elim
  · exact le_antisymm ij ji⟩

def schedule (F : Frame A R T) : List F.E := Finset.univ.sort (orderKey F)
def required (D : F.Graph (· ≤ ·)) (a b : F.E) := F.atTime a < F.atTime b ∨ precedes D a b
theorem chronology (D : F.Graph (· ≤ ·)) :
    (schedule F).Nodup ∧ (∀ v : F.E, v ∈ schedule F) ∧ MST.Schedules.Sorted (R:=required D) (schedule F) := by
  refine ⟨Finset.sort_nodup .., fun _ => (Finset.mem_sort _).mpr (Finset.mem_univ _),?_⟩
  apply (Finset.pairwise_sort Finset.univ (orderKey F)).imp
  intro a b ord bad
  rcases ord with t|⟨t,n⟩
  · rcases bad with h|h
    · exact (asymm t h)
    · exact (not_lt_of_ge (causal_data D h).2) t
  · rcases bad with h|h
    · exact h.ne t.symm
    · exact (not_lt_of_ge n) (causal_data D h).1

theorem same_time_swap (D : F.Graph (· ≤ ·)) {a b : F.E} (ab : ¬required D a b) (ba : ¬required D b a) :
    F.atTime a = F.atTime b ∧ ¬precedes D a b ∧ ¬precedes D b a :=
  ⟨le_antisymm (le_of_not_gt (fun h=>ba (.inl h))) (le_of_not_gt (fun h=>ab (.inl h))),
    fun h=>ab (.inr h),fun h=>ba (.inr h)⟩
theorem schedules_connected (D : F.Graph (· ≤ ·)) {l m : List F.E}
    (nodupL : l.Nodup) (nodupM : m.Nodup) (allL : ∀ v, v ∈ l) (allM : ∀ v, v ∈ m)
    (hl : MST.Schedules.Sorted (R:=required D) l) (hm : MST.Schedules.Sorted (R:=required D) m) :
    MST.Schedules.Moves (required D) l m :=
  MST.Schedules.linear_extensions ((List.perm_ext_iff_of_nodup nodupL nodupM).2 (fun v => ⟨fun _ => allM v,fun _ => allL v⟩)) hl hm
end MST.Ports.Frame

