import MSTMath.ScheduleCoherence
import MSTMath.GraphSoundness
noncomputable section
namespace MST.Wires
open MST.Diagrams MST.Diagrams.Free
universe u v
set_option autoImplicit false
variable {A R T : Type u} {S : Ports.Signature A R} {le : T → T → Prop}
variable {lr : ∀ t,le t t} {lt : ∀ {s t u},le s t→le t u→le s u}
variable {a b : Word A T} {p q : Term S le a b}

theorem test_color {X:Type v} (p:Term S le a b) (c:Src p→X) :
    traceTest p (inputs p c) (outputs p c) (marks p c) := by
  let s := Scene.run p (fun i=>c (.inl i)) (fun i=>c (.inr i))
  have eq : s.src=c := by funext i; cases i <;> rfl
  rw [←eq,s.outputs_eq,s.marks_eq]
  exact s.test_of_scene

def baseColor (p:Term S le a b) : Src p → A × T :=
  Sum.elim a.get (fun ⟨e,i⟩ => ((S.outputs (tag p e).1).get i,(tag p e).2))
theorem input_color (p:Term S le a b) : (inputs p id).map (baseColor p)=a := by
  rw [inputs,List.map_ofFn]; exact List.ofFn_get a
theorem typed_color (p:Term S le a b) : Schedule.TypedSources S (baseColor p) (marks p id) := by
  intro m hm
  obtain ⟨e,_,rfl⟩ := Multiset.mem_map.1 hm
  change (List.ofFn _).map (baseColor p) = atDate (tag p e).2 (S.outputs (tag p e).1)
  rw [List.map_ofFn,atDate]
  have v := congrArg (List.map (fun s=> (s,(tag p e).2))) (List.ofFn_get (S.outputs (tag p e).1))
  rw [List.map_ofFn] at v
  exact v

theorem source_distinct (p:Term S le a b) :
    ((inputs p id : Multiset (Src p)) + Schedule.issued (marks p id)).Nodup := by
  letI := finiteOcc p
  let f (e:Occ p) := List.ofFn (fun i:Fin (S.outputs (tag p e).1).length =>
    (Sum.inr ⟨e,i⟩ : Src p))
  unfold Schedule.issued marks bagOf
  rw [Multiset.bind_map]
  change ((inputs p id : Multiset (Src p)) + Finset.univ.val.bind (fun e => (f e:Multiset (Src p)))).Nodup
  refine Multiset.nodup_add.2 ⟨Multiset.coe_nodup.2 (List.nodup_ofFn.2 ?_),
    Multiset.nodup_bind.2 ⟨?_,Multiset.Nodup.pairwise ?_ Finset.univ.nodup⟩,
    Multiset.disjoint_left.2 ?_⟩
  · exact Sum.inl_injective
  · intro e _
    refine Multiset.coe_nodup.2 (List.nodup_ofFn.2 ?_)
    intro i j h
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
  · intro e _ e' _ h
    apply Multiset.disjoint_left.2
    intro t ht ht'
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 ht)
    obtain ⟨j,hj⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 ht')
    exact h (Sigma.mk.inj (Sum.inr.inj hj.symm)).1
  · intro t ht ht'
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 ht)
    obtain ⟨e,_,he⟩ := Multiset.mem_bind.1 ht'
    obtain ⟨j,hj⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 he)
    contradiction

namespace GraphIso
variable (e:GraphIso p q)
def color : Src q → Src p := (portMap S.outputs e.vertex e.labels (endPos a)).symm
theorem color_src (j:Src p) : e.color (portMap S.outputs e.vertex e.labels (endPos a) j)=j :=
  Equiv.symm_apply_apply _ _
theorem color_snk (j:Snk p) :
    seen q e.color (portMap S.inputs e.vertex e.labels (endPos b) j)=seen p id j := by
  obtain ⟨i,rfl⟩ := (interpret p).surjective j
  unfold seen; rw [←e.wires,Equiv.symm_apply_apply,Equiv.symm_apply_apply,e.color_src]; rfl
theorem color_inputs : inputs q e.color=inputs p id := by
  unfold inputs; exact congrArg List.ofFn (funext fun i=>e.color_src (.inl i))
theorem color_outputs : outputs q e.color=outputs p id := by
  unfold outputs; exact congrArg List.ofFn (funext fun i=>e.color_snk (.inl i))
theorem color_mark (v:Occ p) : eventMark q e.color (e.vertex v)=eventMark p id v := by
  have ins : (S.inputs (tag p v).1).length = (S.inputs (tag q (e.vertex v)).1).length := by rw [e.labels]
  have outs : (S.outputs (tag p v).1).length = (S.outputs (tag q (e.vertex v)).1).length := by rw [e.labels]
  have hi : (eventMark q e.color (e.vertex v)).ins=(eventMark p id v).ins := by
    let f := fun i:Fin (S.inputs (tag q (e.vertex v)).1).length => seen q e.color (.inr ⟨e.vertex v,i⟩)
    apply (Scene.read_cast f ins).symm.trans
    exact congrArg List.ofFn (funext fun i => e.color_snk (.inr ⟨v,i⟩))
  have ho : (eventMark q e.color (e.vertex v)).outs=(eventMark p id v).outs := by
    let f := fun i:Fin (S.outputs (tag q (e.vertex v)).1).length => e.color (.inr ⟨e.vertex v,i⟩)
    apply (Scene.read_cast f outs).symm.trans
    exact congrArg List.ofFn (funext fun i => e.color_src (.inr ⟨v,i⟩))
  change Mark.mk _ _ (eventMark q e.color (e.vertex v)).ins (eventMark q e.color (e.vertex v)).outs=_
  rw [hi,ho]
  exact congrArg (fun w:R×T=>Mark.mk w.1 w.2 (eventMark p id v).ins (eventMark p id v).outs) (e.labels v).symm
theorem color_marks : marks q e.color = marks p id := by
  letI := finiteOcc p
  letI := finiteOcc q
  unfold marks bagOf
  rw [←Finset.map_univ_equiv e.vertex,Finset.map_val,Multiset.map_map]
  exact congrArg (fun k => Multiset.map k Finset.univ.val) (funext e.color_mark)
include e in
theorem transport : traceTest q (inputs p id) (outputs p id) (marks p id) := by
  have h := test_color q e.color
  rw [e.color_inputs,e.color_outputs,e.color_marks] at h; exact h
end GraphIso

/-- Reverse implication of R03 T2, on literal, boundary-fixing graphical
isomorphism. The proof uses no common-order or common-term assumption. -/
theorem T2_complete (lr : ∀ t,le t t) (lt : ∀ {s t u},le s t→le t u→le s u)
    (e:GraphIso p q) : Eqn lr lt p q := by
  let D := Box.one (S:=S) (lr:=lr) (lt:=lt) a
  have h : Box.Delay ((inputs p id).map (baseColor p)) a D := by
    rw [input_color]; exact Box.Delay.refl a
  obtain ⟨f,i,F,I,eqp⟩ := Schedule.normalize p (test_color p id) (typed_color p) h
  obtain ⟨g,j,G,J,eqq⟩ := Schedule.normalize q e.transport (typed_color p) h
  have fresh : Schedule.Fresh (outputs p id) (marks p id) := by
    unfold Schedule.Fresh; rw [←F.balance]; exact source_distinct p
  rw [F.unique G fresh,I.unique J] at eqp
  have eq := eqp.trans eqq.symm
  unfold D at eq
  rw [Box.left (Box.src_raw p).symm,Box.left (Box.src_raw q).symm] at eq
  exact Box.raw_eq eq

theorem T2 (lr : ∀ t,le t t) (lt : ∀ {s t u},le s t→le t u→le s u)
    (p q:Term S le a b) :
    Eqn lr lt p q ↔ Nonempty (GraphIso p q) :=
  ⟨T2_sound,fun h=>h.elim (T2_complete lr lt)⟩
end MST.Wires
