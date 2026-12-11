import MST.Future
import Mathlib.Algebra.Order.Quantale
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image
namespace MST.Graded
open Quantale
universe u
variable {V : Type u} [CompleteLattice V] [CommMonoid V] [IsQuantale V]
abbrev Rel (A B : Type*) (V : Type*) := A → B → V
noncomputable def compose {A B C : Type*} (r : Rel A B V) (s : Rel B C V) : Rel A C V :=
  fun a c => ⨆ b, r a b * s b c
noncomputable def graph {A B : Type*} (f : A → B) : Rel A B V := by
  classical
  exact fun a b => if f a = b then 1 else ⊥
theorem on_graph {A B C : Type*} (f : A → B) (s : Rel B C V) :
    compose (graph f) s = fun a c => s (f a) c := by
  classical
  funext a c; apply le_antisymm
  · apply iSup_le; intro b
    by_cases h : f a = b <;> simp [graph,h,bot_mul]
  · exact le_iSup_of_le (f a) (by simp [graph])
theorem right_id {A B : Type*} (r : Rel A B V) : compose r (graph id) = r := by
  classical
  funext a b; apply le_antisymm
  · apply iSup_le; intro c
    by_cases h : c = b <;> simp [graph,h,mul_bot]
  · exact le_iSup_of_le b (by simp [graph])
theorem assoc {A B C D : Type*} (r : Rel A B V) (s : Rel B C V) (t : Rel C D V) :
    compose (compose r s) t = compose r (compose s t) := by
  funext a d
  simp only [compose,iSup_mul_distrib,mul_iSup_distrib,mul_assoc]
  exact iSup_comm
theorem graph_comp {A B C : Type*} (f : A → B) (g : B → C) :
    compose (graph (V:=V) f) (graph g) = graph (g ∘ f) := on_graph f (graph g)

noncomputable def tensor {A B C D : Type*} (r : Rel A B V) (s : Rel C D V) :
    Rel (A × C) (B × D) V := fun ac bd => r ac.1 bd.1 * s ac.2 bd.2
theorem interchange {A B C A' B' C' : Type*} (r : Rel A B V) (s : Rel B C V)
    (r' : Rel A' B' V) (s' : Rel B' C' V) :
    compose (tensor r r') (tensor s s') = tensor (compose r s) (compose r' s') := by
  funext a c
  simp only [compose,tensor,iSup_prod,iSup_mul_distrib,mul_iSup_distrib]
  conv_rhs => rw [iSup_comm]
  exact iSup_congr (fun _ => iSup_congr (fun _ => by ac_rfl))
theorem graph_tensor {A B C D : Type*} (f : A → B) (g : C → D) :
    tensor (graph (V:=V) f) (graph g) = graph (Prod.map f g) := by
  classical
  funext a b
  by_cases h : f a.1 = b.1 <;> by_cases k : g a.2 = b.2 <;>
    simp [tensor,graph,Prod.ext_iff,h,k,mul_bot]
noncomputable def nary {A X : Fin n → Type u} {Y : Type u}
    (r : (i : Fin n) → Rel (A i) (X i) V) (out : Rel ((i : Fin n) → X i) Y V) :
    Rel ((i : Fin n) → A i) Y V := compose (fun a x => ∏ i, r i (a i) (x i)) out

variable {X Y X' Y' X'' Y'' : Type*}
structure Hom [LE V] (R : Rel X Y V) (S : Rel X' Y' V) where
  left : X → X'
  right : Y → Y'
  law : ∀ x y, R x y ≤ S (left x) (right y)

section
variable {L : Type*} [Preorder L] {R : Rel X Y L} {S : Rel X' Y' L} {T : Rel X'' Y'' L}
def homId (R : Rel X Y L) : Hom R R := ⟨id,id,fun _ _ => le_rfl⟩
def homComp (f : Hom R S) (g : Hom S T) : Hom R T :=
  ⟨g.left ∘ f.left,g.right ∘ f.right,fun x y => (f.law x y).trans (g.law _ _)⟩
/-- Faces include the empty face even when the right-hand witness set is empty. -/
def face (R : Rel X Y L) (t : L) (s : Finset X) := s = ∅ ∨ ∃ y, ∀ x ∈ s, t ≤ R x y
theorem downward (t : L) {s z : Finset X} (h : face R t s) (hz : z ⊆ s) : face R t z := by
  rcases h with rfl|⟨y,hy⟩
  · exact Or.inl (Finset.subset_empty.mp hz)
  · exact Or.inr ⟨y,fun x hx => hy x (hz hx)⟩
theorem threshold {u t : L} (hu : u ≤ t) {s : Finset X} : face R t s → face R u s := by
  rintro (h|⟨y,hy⟩); exact Or.inl h; exact Or.inr ⟨y,fun x hx => hu.trans (hy x hx)⟩
theorem map_face [DecidableEq X'] (f : Hom R S) {t : L} {s : Finset X} :
    face R t s → face S t (s.image f.left) := by
  rintro (rfl|⟨y,hy⟩)
  · exact Or.inl (by simp)
  · refine Or.inr ⟨f.right y,?_⟩
    intro x' hx'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hx'
    exact (hy _ hx).trans (f.law x y)
theorem empty_witness [IsEmpty Y] {s : Finset X} {t : L} : face R t s ↔ s = ∅ :=
  ⟨fun h => h.elim id (fun ⟨y,_⟩ => isEmptyElim y),Or.inl⟩
theorem image_identity [DecidableEq X] (s : Finset X) : s.image (homId R).left = s := Finset.image_id
theorem image_compose [DecidableEq X'] [DecidableEq X''] (f : Hom R S) (g : Hom S T)
    (s : Finset X) : (s.image f.left).image g.left = s.image (homComp f g).left := Finset.image_image ..
end
end MST.Graded
