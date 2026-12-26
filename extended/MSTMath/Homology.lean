import MSTMath.Chains

noncomputable section
namespace MST.Chains
open Submodule
variable {X Y Z : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem push_id (c : Space X) : push id c = c := by
  have hh : (push id : Space X →ₗ[F2] Space X) = LinearMap.id := by
    apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext; intro z
    change push id (Finsupp.single s z) = Finsupp.single s z
    have e : Finsupp.single s z = z • basisVector s := by simp [basisVector,Finsupp.smul_single]
    rw [e,map_smul,push_single]; simp [vertexImage]
  exact LinearMap.congr_fun hh c

omit [DecidableEq X] in
theorem push_comp (f : X → Y) (g : Y → Z) (c : Space X) :
    push (g ∘ f) c = push g (push f c) := by
  have e : push (g ∘ f) = (push g).comp (push f) := by
    apply Finsupp.lhom_ext'; intro s; apply LinearMap.ext; intro z
    change push (g ∘ f) (Finsupp.single s z) = push g (push f (Finsupp.single s z))
    have hh : Finsupp.single s z = z • basisVector s := by simp [basisVector,Finsupp.smul_single]
    rw [hh,map_smul,map_smul,map_smul,push_single,push_single]
    congr 1
    by_cases hi : (s.image f).card = s.card
    · simp [vertexImage,push_single,Finset.image_image,hi]
    · have le1 : ((s.image f).image g).card ≤ (s.image f).card := Finset.card_image_le
      rw [Finset.image_image] at le1
      have hn : (s.image (g ∘ f)).card ≠ s.card := (lt_of_le_of_lt le1 (lt_of_le_of_ne Finset.card_image_le hi)).ne
      simp [vertexImage,hi,hn]
  exact LinearMap.congr_fun e c

def stock (K : Finset X → Prop) (k : Nat) : Submodule F2 (Space X) :=
  span F2 {c | ∃ s, K s ∧ s.card = k+1 ∧ c = basisVector s}
def closedFaces (K : Finset X → Prop) := ∀ s z, K s → z ⊆ s → K z

theorem differential {K : Finset X → Prop} (cl : closedFaces K) (k : Nat) :
    stock K (k+1) ≤ (stock K k).comap boundary := by
  apply span_le.mpr
  rintro _ ⟨s,hs,hk,rfl⟩
  change boundary (basisVector s) ∈ stock K k
  rw [boundary_single,faces,ite_eq_left (show 1 < s.card by omega)]
  apply Submodule.sum_mem
  intro i hi
  exact subset_span ⟨s.erase i,cl _ _ hs (Finset.erase_subset _ _),by rw [Finset.card_erase_of_mem hi,hk]; omega,rfl⟩

omit [DecidableEq X] in
theorem stock_map (K : Finset X → Prop) (K' : Finset Y → Prop) (f : X → Y)
    (simplicial : ∀ s, K s → K' (s.image f)) (k : Nat) :
    stock K k ≤ (stock K' k).comap (push f) := by
  apply span_le.mpr
  rintro _ ⟨s,hs,hk,rfl⟩
  change push f (basisVector s) ∈ stock K' k
  rw [push_single,vertexImage]
  split
  next he => exact subset_span ⟨s.image f,simplicial s hs,he.trans hk,rfl⟩
  next => exact Submodule.zero_mem _

def cycles (K : Finset X → Prop) (k : Nat) := stock K k ⊓ LinearMap.ker boundary
def boundaries (K : Finset X → Prop) (k : Nat) :=
  ((stock K (k+1)).map boundary).comap (cycles K k).subtype
def homologous (K : Finset X → Prop) (k : Nat) : Setoid ↥(cycles K k) where
  r x y := x.val - y.val ∈ (stock K (k+1)).map boundary
  iseqv := ⟨fun x => by simp, fun {x y} h => by
    simpa using Submodule.neg_mem ((stock K (k+1)).map boundary) h,
    fun {x y z} hx hy => by simpa using Submodule.add_mem ((stock K (k+1)).map boundary) hx hy⟩
abbrev H (K : Finset X → Prop) (k : Nat) := Quotient (homologous K k)

theorem all_boundaries_are_cycles {K : Finset X → Prop} (cl : closedFaces K) (k : Nat) :
    (stock K (k+1)).map boundary ≤ cycles K k := by
  rintro _ ⟨c,hc,rfl⟩
  exact ⟨differential cl k hc,L6 c⟩

noncomputable def cycleMap (K : Finset X → Prop) (K' : Finset Y → Prop) (f : X → Y)
    (hs : ∀ s, K s → K' (s.image f)) (k : Nat) : cycles K k →ₗ[F2] cycles K' k :=
  ((push f).comp (cycles K k).subtype).codRestrict _ fun c =>
    ⟨stock_map K K' f hs k c.property.1,by
      change boundary (push f c.val) = 0
      rw [L7,show boundary c.val = 0 from c.property.2,map_zero]⟩

noncomputable def homMap (K : Finset X → Prop) (K' : Finset Y → Prop) (f : X → Y)
    (hs : ∀ s, K s → K' (s.image f)) (k : Nat) : H K k → H K' k :=
  Quotient.map (cycleMap K K' f hs k) (by
    rintro x y ⟨v,hv,he⟩
    refine ⟨push f v,stock_map K K' f hs (k+1) hv,?_⟩
    change boundary (push f v) = push f x.val - push f y.val
    rw [L7,he,map_sub])

theorem H_identity (K : Finset X → Prop) (k : Nat) (x : H K k) :
    homMap K K id (fun s h => by simpa using h) k x = x := by
  induction x using Quotient.inductionOn with
  | _ x => exact congrArg (Quotient.mk (homologous K k)) (Subtype.ext (push_id x.val))

theorem H_compose (K : Finset X → Prop) (K' : Finset Y → Prop) (K'' : Finset Z → Prop)
    (f : X → Y) (g : Y → Z) (hf : ∀ s, K s → K' (s.image f)) (hg : ∀ s, K' s → K'' (s.image g))
    (k : Nat) (x : H K k) :
    homMap K K'' (g ∘ f) (fun s h => by simpa [Finset.image_image] using hg _ (hf s h)) k x =
      homMap K' K'' g hg k (homMap K K' f hf k x) := by
  induction x using Quotient.inductionOn with
  | _ x => exact congrArg (Quotient.mk (homologous K'' k)) (Subtype.ext (push_comp f g x.val))

end MST.Chains
