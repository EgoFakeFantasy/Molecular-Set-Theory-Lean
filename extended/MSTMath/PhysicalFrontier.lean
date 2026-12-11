import MSTMath.Bundles
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.FinRange
noncomputable section
namespace MST.Ports.Frame.Network
open MST.Wires MST.Diagrams
universe u
variable {A R T : Type u} {F : Frame A R T} {le : T → T → Prop} (G : F.Graph le)
def sourceName (i : F.Src) := (F.srcSort i,F.srcTime i)
def endName (i : F.Src) := (F.snkSort (G.wire.toFun i),F.snkTime (G.wire.toFun i))
def startLabels (F : Frame A R T) : List F.Src := List.ofFn Sum.inl
def endLabels := List.ofFn (fun i : Fin F.outs.length => G.wire.invFun (.inl i))
def inLabels (v : F.E) := List.ofFn (fun i : F.Input v => G.wire.invFun (.inr ⟨v,i⟩))
def outLabels (F : Frame A R T) (v : F.E) : List F.Src := List.ofFn (fun i : F.Output v => Sum.inr ⟨v,i⟩)
def front (k : Nat) := (Finset.univ.filter (fun i : F.Src => F.born i≤k ∧ k<F.readAt (G.wire.toFun i))).toList
def along (k : Nat) := (Finset.univ.filter (fun i : F.Src => F.born i≤k ∧ k+1<F.readAt (G.wire.toFun i))).toList
@[simp] theorem in_front {k i} : i∈front G k ↔ F.born i≤k ∧ k<F.readAt (G.wire.toFun i) := by classical simp [front]
@[simp] theorem in_along {k i} : i∈along G k ↔ F.born i≤k ∧ k+1<F.readAt (G.wire.toFun i) := by classical simp [along]
theorem inv_inj : Function.Injective G.wire.invFun := Function.LeftInverse.injective G.wire.rightInv
theorem inputs_nodup (v) : (inLabels G v).Nodup := List.nodup_ofFn.2 (by
  intro i j h; have H := Sum.inr.inj (inv_inj G h); cases H; rfl)
theorem outputs_nodup (v) : (outLabels F v).Nodup := List.nodup_ofFn.2 (by
  intro i j h; have H := Sum.inr.inj h; cases H; rfl)

theorem in_event {v : F.E} {s : F.Src} :
    s∈inLabels G v ↔ F.readAt (G.wire.toFun s)=v.val+1 := by
  constructor
  · intro h; obtain ⟨i,rfl⟩ := List.mem_ofFn.1 h; rw [G.wire.rightInv]; rfl
  · intro h; have ve := v.isLt
    cases eqn : G.wire.toFun s with
    | inl i => rw [eqn] at h; change F.events+1=v.val+1 at h; omega
    | inr e =>
      obtain ⟨w,i⟩ := e; rw [eqn] at h
      have wv : w=v := Fin.ext (Nat.succ.inj h); subst w
      exact List.mem_ofFn.2 ⟨i,(congrArg G.wire.invFun eqn).symm.trans (G.wire.leftInv _)⟩
theorem out_event {v : F.E} {s : F.Src} :
    s∈outLabels F v ↔ F.born s=v.val+1 := by
  constructor
  · intro h; obtain ⟨_,rfl⟩ := List.mem_ofFn.1 h; rfl
  · intro h; rcases s with i|⟨w,i⟩
    · change 0=v.val+1 at h; omega
    · have wv : w=v := Fin.ext (Nat.succ.inj h); subst w; exact List.mem_ofFn.2 ⟨i,rfl⟩
theorem in_start {s : F.Src} : s∈startLabels F ↔ F.born s=0 := by
  cases s with
  | inl i => exact ⟨fun _ => rfl,fun _ => List.mem_ofFn.2 ⟨i,rfl⟩⟩
  | inr e => obtain ⟨v,i⟩ := e; simp [startLabels,List.mem_ofFn,born]
theorem in_end {s : F.Src} : s∈endLabels G ↔ F.readAt (G.wire.toFun s)=F.events+1 := by
  constructor
  · intro h; obtain ⟨i,rfl⟩:=List.mem_ofFn.1 h; rw [G.wire.rightInv]; rfl
  · intro h; cases eqn : G.wire.toFun s with
    | inl i => exact List.mem_ofFn.2 ⟨i,(congrArg G.wire.invFun eqn).symm.trans (G.wire.leftInv _)⟩
    | inr e =>
      obtain ⟨w,i⟩ := e; rw [eqn] at h; change w.val+1=F.events+1 at h; have hw := w.isLt; omega

theorem enter (v:F.E) : (front G v.val).Perm (inLabels G v++along G v.val) := by
  classical
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_append.2 ⟨inputs_nodup G _,Finset.nodup_toList _,?_⟩)).2
  · intro s; change s∈front G v.val ↔ s∈inLabels G v++along G v.val; rw [in_front,List.mem_append,in_event,in_along]; have := G.order s; omega
  · intro s hs t ht same; subst t; have e := (in_event G).1 hs; have h := (in_along G).1 ht; omega
theorem leave (v:F.E) : (outLabels F v++along G v.val).Perm (front G (v.val+1)) := by
  classical
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.2 ⟨outputs_nodup (F:=F) _,Finset.nodup_toList _,?_⟩) (Finset.nodup_toList _)).2
  · intro s; change s∈outLabels F v++along G v.val ↔ s∈front G (v.val+1); rw [in_front,List.mem_append,out_event,in_along]; have := G.order s; omega
  · intro s hs t ht same; subst t; have e := out_event.1 hs; have h := (in_along G).1 ht; omega
theorem start_perm : (startLabels F).Perm (front G 0) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 Sum.inl_injective) (Finset.nodup_toList _)).2
  intro s; change s∈startLabels F ↔ s∈front G 0; rw [in_start,in_front]; have := G.order s; omega
theorem end_perm : (front G F.events).Perm (endLabels G) := by
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_ofFn.2 ((inv_inj G).comp Sum.inl_injective))).2
  intro s; change s∈front G F.events ↔ s∈endLabels G; rw [in_front,in_end]; have := G.order s
  have ub : F.readAt (G.wire.toFun s) ≤ F.events+1 := by
    rcases G.wire.toFun s with j|⟨v,i⟩
    · rfl
    · change v.val+1≤F.events+1; have := v.isLt; omega
  omega
end MST.Ports.Frame.Network
