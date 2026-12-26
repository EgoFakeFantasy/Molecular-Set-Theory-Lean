import MSTMath.Persistence
noncomputable section
namespace MST.Triangle
open MST.Chains MST.Graded MST.Persistence
abbrev V := Fin 3
/-- Twice the printed grade, so levels 2, 1 and 0 denote 1, 1/2 and 0. -/
def grade (i j : V) : Nat :=
  if j=0 then (if i=2 then 1 else 2) else
  if j=1 then (if i=0 then 0 else 2) else (if i=1 then 0 else 2)
abbrev Face (t : Nat) := face grade t
instance (t) (s : Finset V) : Decidable (Face t s) :=
  inferInstanceAs (Decidable (s=∅ ∨ ∃ j : Fin 3, ∀ i ∈ s, t ≤ grade i j))

theorem triangles : (∀ s : Finset V, Face 2 s ↔ s.card ≤ 2) ∧
    (∀ s : Finset V, Face 1 s) ∧ (∀ s : Finset V, Face 0 s) := by decide

def e01 : Finset V := {0,1}
def e02 : Finset V := {0,2}
def e12 : Finset V := {1,2}
def fill : Finset V := {0,1,2}
def z : Space V := basisVector e01 + basisVector e02 + basisVector e12
theorem fill_boundary : boundary (basisVector fill) = z := by
  rw [boundary_single,faces,ite_eq_left (show 1<fill.card by decide)]
  have d0 : fill.erase 0=e12 := by decide
  have d1 : fill.erase 1=e02 := by decide
  have d2 : fill.erase 2=e01 := by decide
  change ∑ i ∈ ({0,1,2}:Finset V), basisVector (fill.erase i) = _
  simp [d0,d1,d2,z,add_comm,add_assoc]

theorem z_ne : z ≠ 0 := by
  intro h
  have e := congrArg (fun c : Space V => c e01) h
  have d1 : e02≠e01 := by decide
  have d2 : e12≠e01 := by decide
  simp [z,basisVector,d1,d2] at e

theorem zclosed : boundary z=0 := by rw [←fill_boundary]; exact L6 _

theorem disk (t) (ok : Face t fill) : basisVector fill ∈ stock (Face t) 2 :=
  Submodule.subset_span ⟨fill,ok,by decide,rfl⟩

theorem zstock : z ∈ stock (Face 2) 1 := by
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact Submodule.subset_span ⟨e01,by decide,by decide,rfl⟩
    · exact Submodule.subset_span ⟨e02,by decide,by decide,rfl⟩
  · exact Submodule.subset_span ⟨e12,by decide,by decide,rfl⟩

def highCycle : cycles (Face 2) 1 := ⟨z,zstock,zclosed⟩
def cycleClass : vectorH (Face 2) 1 := QuotientAddGroup.mk highCycle

theorem noHighDisk : stock (Face 2) 2=⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.2
  rintro _ ⟨s,hs,hc,rfl⟩
  have hh := (triangles.1 s).1 hs; omega

theorem highClass_nonzero : cycleClass ≠ 0 := by
  intro h
  have mem := (QuotientAddGroup.eq_zero_iff _).1 h
  change z ∈ (stock (Face 2) 2).map boundary at mem
  rw [noHighDisk,Submodule.map_bot,Submodule.mem_bot] at mem
  exact z_ne mem

/-- Evaluation of the *actual* linear map on the cycle class, not a
deduction merely from the dimensions of the two groups. -/
theorem restrict_kills_cycle {t : Nat} (ht : t ≤ 2) (full : Face t fill) :
    restrict grade 1 ht cycleClass = 0 := by
  change QuotientAddGroup.mk (cycleMap _ _ id (fun s h => by simpa using threshold ht h) 1 highCycle) = _
  apply (QuotientAddGroup.eq_zero_iff _).2
  change push id z ∈ (stock (Face t) 2).map boundary
  rw [push_id]
  exact ⟨basisVector fill,disk t full,fill_boundary⟩

theorem printed_transition : cycleClass ≠ 0 ∧
    restrict grade 1 (show 1≤2 by decide) cycleClass = 0 ∧
    restrict grade 1 (show 0≤2 by decide) cycleClass = 0 :=
  ⟨highClass_nonzero,restrict_kills_cycle _ (triangles.2.1 _),restrict_kills_cycle _ (triangles.2.2 _)⟩
def v0 : Finset V := {0}
def v1 : Finset V := {1}
def v2 : Finset V := {2}
theorem simp01 : boundary (basisVector e01) = basisVector v0 + basisVector v1 := by
  rw [boundary_single,faces,ite_eq_left (show 1<e01.card by decide)]
  have a : e01.erase 0=v1 := by decide
  have b : e01.erase 1=v0 := by decide
  change ∑ i ∈ ({0,1}:Finset V), basisVector (e01.erase i) = _
  simp [a,b,add_comm]
theorem simp02 : boundary (basisVector e02) = basisVector v0 + basisVector v2 := by
  rw [boundary_single,faces,ite_eq_left (show 1<e02.card by decide)]
  have a : e02.erase 0=v2 := by decide
  have b : e02.erase 2=v0 := by decide
  change ∑ i ∈ ({0,2}:Finset V), basisVector (e02.erase i) = _
  simp [a,b,add_comm]
theorem simp12 : boundary (basisVector e12) = basisVector v1 + basisVector v2 := by
  rw [boundary_single,faces,ite_eq_left (show 1<e12.card by decide)]
  have a : e12.erase 1=v2 := by decide
  have b : e12.erase 2=v1 := by decide
  change ∑ i ∈ ({1,2}:Finset V), basisVector (e12.erase i) = _
  simp [a,b,add_comm]

theorem three_generators (t k) (i j l : Finset V)
    (all : ∀ s : Finset V, s.card=k+1 → s=i ∨ s=j ∨ s=l)
    {c : Space V} (hc : c ∈ stock (Face t) k) :
    ∃ a b d : F2, c = a • basisVector i + b • basisVector j + d • basisVector l := by
  induction hc using Submodule.span_induction with
  | mem x h =>
    obtain ⟨s,_,hs,rfl⟩ := h
    rcases all s hs with rfl|rfl|rfl
    · exact ⟨1,0,0,by simp⟩
    · exact ⟨0,1,0,by simp⟩
    · exact ⟨0,0,1,by simp⟩
  | zero => exact ⟨0,0,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,c,rfl⟩ := hx
    obtain ⟨d,e,f,rfl⟩ := hy
    exact ⟨a+d,b+e,c+f,by simp only [add_smul]; ac_rfl⟩
  | smul m x _ hx =>
    obtain ⟨a,b,c,rfl⟩ := hx
    exact ⟨m*a,m*b,m*c,by simp [smul_add,mul_smul]⟩

theorem one_cycles {t : Nat} (c : cycles (Face t) 1) : c.val=0 ∨ c.val=z := by
  obtain ⟨a,b,d,h⟩ := three_generators t 1 e01 e02 e12 (by decide) c.property.1
  have hc : boundary c.val=0 := c.property.2
  rw [h,map_add,map_add,map_smul,map_smul,map_smul,simp01,simp02,simp12] at hc
  have atzero := congrArg (fun c : Space V => c v0) hc
  have atone := congrArg (fun c : Space V => c v1) hc
  have d01 : v0≠v1 := by decide
  have d02 : v0≠v2 := by decide
  have d12 : v1≠v2 := by decide
  simp [basisVector,d01,d02.symm,d01.symm,d12.symm] at atzero atone
  have bits : ∀ q:F2, q=0 ∨ q=1 := by decide
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;>
    rcases bits d with rfl|rfl <;> simp_all [z]

theorem H1_high_values (x : vectorH (Face 2) 1) : x=0 ∨ x=cycleClass := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rcases one_cycles c with hz|hz
    · have e : c=0 := Subtype.ext hz; simp [e]
    · have e : c=highCycle := Subtype.ext hz; simp [e,cycleClass]

def H1_high : F2 ≃ₗ[F2] vectorH (Face 2) 1 :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ cycleClass) ⟨by
    intro a b h
    have bits : ∀ q:F2, q=0 ∨ q=1 := by decide
    rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;>
      simp_all [LinearMap.toSpanSingleton_apply,highClass_nonzero,highClass_nonzero.symm],by
    intro x
    rcases H1_high_values x with rfl|rfl
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩⟩

theorem H1_low (t : Nat) (hf : Face t fill) (x : vectorH (Face t) 1) : x=0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    apply (QuotientAddGroup.eq_zero_iff c).2
    change c.val ∈ (stock (Face t) 2).map boundary
    rcases one_cycles c with e|e
    · rw [e]; exact Submodule.zero_mem _
    · rw [e]; exact ⟨_,disk t hf,fill_boundary⟩

def pointCycle (t : Nat) (ht : t≤2) (i : V) : cycles (Face t) 0 := by
  refine ⟨basisVector {i},Submodule.subset_span ⟨{i},threshold ht ((triangles.1 _).2 (by simp)),by simp,rfl⟩,?_⟩
  change boundary (basisVector {i}) = 0
  simp [faces]

def pointClass (t : Nat) (ht : t≤2) : vectorH (Face t) 0 :=
  QuotientAddGroup.mk (pointCycle t ht 0)

def parity : Space V →ₗ[F2] F2 := Finsupp.linearCombination _ (fun _ => 1)
@[simp] theorem parity_one (s : Finset V) : parity (basisVector s) = 1 := by
  simp [parity,basisVector]
theorem parity_edges {t : Nat} {c : Space V} (hc : c∈stock (Face t) 1) :
    parity (boundary c)=0 := by
  obtain ⟨a,b,d,rfl⟩ := three_generators t 1 e01 e02 e12 (by decide) hc
  simp only [map_add,map_smul,simp01,simp02,simp12,parity_one,ZModModule.add_self,smul_zero]
theorem point_ne (t : Nat) (ht : t≤2) : pointClass t ht ≠ 0 := by
  intro h
  have hm := (QuotientAddGroup.eq_zero_iff _).1 h
  change basisVector v0 ∈ (stock (Face t) 1).map boundary at hm
  obtain ⟨c,hc,e⟩ := hm
  have p := parity_edges hc
  rw [e,parity_one] at p
  exact one_ne_zero p

theorem all_points_equal (t : Nat) (ht : t≤2) (i : V) :
    (QuotientAddGroup.mk (pointCycle t ht i) : vectorH (Face t) 0) = pointClass t ht := by
  have e01in : basisVector e01 ∈ stock (Face t) 1 := Submodule.subset_span ⟨e01,threshold ht (by decide : Face 2 e01),by decide,rfl⟩
  have e02in : basisVector e02 ∈ stock (Face t) 1 := Submodule.subset_span ⟨e02,threshold ht (by decide : Face 2 e02),by decide,rfl⟩
  have neg0 : -basisVector v0 = basisVector v0 := neg_eq_iff_add_eq_zero.mpr (cancel _)
  have cases3 : ∀ i : V, i=0 ∨ i=1 ∨ i=2 := by decide
  rcases cases3 i with rfl|rfl|rfl
  · rfl
  · apply QuotientAddGroup.eq_iff_sub_mem.2
    change basisVector v1 - basisVector v0 ∈ (stock (Face t) 1).map boundary
    rw [sub_eq_add_neg,neg0,add_comm]; exact ⟨_,e01in,simp01⟩
  · apply QuotientAddGroup.eq_iff_sub_mem.2
    change basisVector v2 - basisVector v0 ∈ (stock (Face t) 1).map boundary
    rw [sub_eq_add_neg,neg0,add_comm]; exact ⟨_,e02in,simp02⟩

theorem H0_values (t) (ht : t≤2) (x : vectorH (Face t) 0) : x=0 ∨ x=pointClass t ht := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    obtain ⟨a,b,d,he⟩ := three_generators t 0 v0 v1 v2 (by decide) c.property.1
    have h : c = a • pointCycle t ht 0 + b • pointCycle t ht 1 + d • pointCycle t ht 2 := Subtype.ext he
    let q := AddMonoidHom.toZModLinearMap 2 (QuotientAddGroup.mk' (relGrp (Face t) 0))
    change q c = _ ∨ q c = _
    rw [h,map_add,map_add,map_smul,map_smul,map_smul]
    have e (i : V) : q (pointCycle t ht i) = pointClass t ht := all_points_equal t ht i
    rw [e,e,e,←add_smul,←add_smul]
    have bits : ∀ q:F2, q=0 ∨ q=1 := by decide
    rcases bits (a+b+d) with b|b <;> simp [b]

def H0 (t : Nat) (ht : t≤2) : F2 ≃ₗ[F2] vectorH (Face t) 0 :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (pointClass t ht)) ⟨by
    intro a b h
    have bits : ∀ q:F2, q=0 ∨ q=1 := by decide
    rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;>
      simp_all [LinearMap.toSpanSingleton_apply,point_ne,Ne.symm (point_ne t ht)],by
    intro x; rcases H0_values t ht x with rfl|rfl
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩⟩

theorem H0_transition {u t} (h : u≤t) (ht : t≤2) (x : F2) :
    restrict grade 0 h (H0 t ht x) = H0 u (h.trans ht) x := by
  change restrict grade 0 h (x • pointClass t ht) = x • pointClass u _
  rw [map_smul]
  congr 1
  change QuotientAddGroup.mk (cycleMap _ _ id (fun s hs => by simpa using threshold h hs) 0 (pointCycle t ht 0)) = _
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  exact push_id _

theorem Hhigher (t : Nat) {k : Nat} (hk : 2 ≤ k) (x : vectorH (Face t) k) : x=0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    suffices h : c.val=0 by have e : c=0 := Subtype.ext h; simp [e]
    by_cases eq : k=2
    · subst k
      have fullonly : ∀ s : Finset V, s.card=3 → s=fill := by decide
      obtain ⟨a,b,d,he⟩ := three_generators t 2 fill fill fill
        (fun s hs => .inl (fullonly s hs)) c.property.1
      rw [←add_smul,←add_smul] at he
      have bits : ∀ q : F2, q=0 ∨ q=1 := by decide
      rcases bits (a+b+d) with hz|ho
      · simpa [hz] using he
      · have hc : boundary c.val=0 := c.property.2
        rw [he,ho,one_smul,fill_boundary] at hc; exact (z_ne hc).elim
    · have bot : stock (Face t) k ≤ ⊥ := by
        apply Submodule.span_le.2
        rintro _ ⟨s,_,hs,rfl⟩
        have hcard : s.card≤3 := by simpa using Finset.card_le_univ s
        omega
      exact (Submodule.mem_bot F2).1 (bot c.property.1)
/-- The nonidentity involution swaps the first two vertices and last two
witnesses; it already preserves the full numerical incidence matrix. -/
def flipV (i : V) : V := if i=0 then 1 else if i=1 then 0 else 2
def flipW (j : V) : V := if j=0 then 0 else if j=1 then 2 else 1

theorem flip_laws : (∀ i, flipV (flipV i)=i) ∧ (∀ j, flipW (flipW j)=j) ∧
    ∀ i j, grade (flipV i) (flipW j) = grade i j := by decide

def flip : Hom grade grade := ⟨flipV,flipW,fun i j => (flip_laws.2.2 i j).ge⟩

theorem edge_flip : (push flipV (basisVector e01) = basisVector e01) ∧
    (push flipV (basisVector e02) = basisVector e12) ∧
    (push flipV (basisVector e12) = basisVector e02) := by
  have a : e01.image flipV=e01 := by decide
  have b : e02.image flipV=e12 := by decide
  have c : e12.image flipV=e02 := by decide
  have d : e12.card=e02.card := by decide
  simp [vertexImage,a,b,c,d]

theorem flip_z : push flipV z=z := by
  simp only [z,map_add,edge_flip.1,edge_flip.2.1,edge_flip.2.2]
  ac_rfl

theorem flip_H1 (x : vectorH (Face 2) 1) : component flip 1 2 x=x := by
  rcases H1_high_values x with rfl|rfl
  · exact map_zero _
  · change QuotientAddGroup.mk (cycleMap _ _ flip.left (fun _ => map_face flip) 1 highCycle) = _
    apply congrArg QuotientAddGroup.mk; apply Subtype.ext; exact flip_z

theorem flip_H0 (t) (ht : t≤2) (x : vectorH (Face t) 0) : component flip 0 t x = x := by
  rcases H0_values t ht x with rfl|rfl
  · exact map_zero _
  · change QuotientAddGroup.mk (cycleMap _ _ flip.left (fun _ => map_face flip) 0 (pointCycle t ht 0)) = _
    rw [←all_points_equal t ht 1]
    apply congrArg QuotientAddGroup.mk; apply Subtype.ext
    change push flipV (basisVector v0) = basisVector v1
    have hh : v0.image flipV=v1 := by decide
    simp [vertexImage,hh,show v0.card=v1.card by decide]
end MST.Triangle
