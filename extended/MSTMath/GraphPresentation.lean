import MSTMath.TermFromNet
noncomputable section
namespace MST.Ports.Frame.Network
open MST.Diagrams MST.Wires
universe u
variable {A R T : Type u} {F : Frame A R T} {le : T → T → Prop}
abbrev D (F : Frame A R T) (le : T → T → Prop) := Term F.sig le F.ins F.outs
def castPorts {p : D F le} (ar : R → List A) (word : Word A T) (v : F.E ≃ Occ p)
    (h : ∀ i,(F.tag i,F.atTime i)=MST.Wires.tag p (v i)) :
    (Fin word.length ⊕ ((i : F.E) × Fin (ar (F.tag i)).length)) ≃
    (Fin word.length ⊕ Slots ar p) :=
  (Equiv.refl (Fin word.length)).sumCongr (Equiv.sigmaCongr v (fun i =>
    finCongr (congrArg (fun q : R×T => (ar q.1).length) (h i))))
/-- This isomorphism fixes boundary positions and each numbered input/output
port, even when the list of species contains repetitions. -/
structure Presents (G : F.Graph le) (p : D F le) where
  vertex : F.E ≃ Occ p
  labels : ∀ i,(F.tag i,F.atTime i)=MST.Wires.tag p (vertex i)
  wires : ∀ i,interpret p (castPorts F.sig.outputs F.ins vertex labels i) =
      castPorts F.sig.inputs F.outs vertex labels (G.wire.toFun i)

/-- Reading the real colored frontier term recovers the *exact* edge bijection,
not just a list of event types or an unconnected collection of timestamps. -/
theorem diagram_of_graph (G : F.Graph le) : ∃ p : D F le, Nonempty (Presents G p) := by
  obtain ⟨p,H⟩ := represents G
  obtain ⟨s,hi,ho,hb⟩ := Scene.actual H
  letI := finiteOcc p
  obtain ⟨e,he⟩ := matchBag (mark G) s.mark hb
  have tags (i) : (F.tag i,F.atTime i)=MST.Wires.tag p (e i) :=
    Prod.ext (congrArg Mark.tag (he i)) (congrArg Mark.clock (he i))
  let fromP := castPorts F.sig.outputs F.ins e tags
  let toP := castPorts F.sig.inputs F.outs e tags
  have source (i : F.Src) : s.src (fromP i)=i := by
    rcases i with i|⟨v,i⟩
    · exact (sameList hi i i rfl).symm
    · exact (sameList (congrArg Mark.outs (he v)) i _ rfl).symm
  have sink (i : F.Snk) : s.snk (toP i)=G.wire.invFun i := by
    rcases i with i|⟨v,i⟩
    · exact (sameList ho i i rfl).symm
    · exact (sameList (congrArg Mark.ins (he v)) i _ rfl).symm
  have inj : Function.Injective s.src := by
    intro x y; obtain ⟨a,rfl⟩ := fromP.surjective x; obtain ⟨b,rfl⟩ := fromP.surjective y
    intro h; exact congrArg fromP ((source a).symm.trans (h.trans (source b)))
  refine ⟨p,⟨e,tags,?_⟩⟩; intro i
  apply (interpret p).symm.injective
  rw [Equiv.symm_apply_apply]
  apply inj
  exact (source i).trans ((G.wire.leftInv i).symm.trans
    ((sink _).symm.trans (s.read_snk _).symm))

end MST.Ports.Frame.Network
namespace MST.Ports.Interfaces.Net
universe u
variable {A R T : Type u} {E : Type} {S : Interfaces A R T E} {le : T → T → Prop}
/-- Essential surjectivity on genuine unnumbered acyclic graphs. Both
relabelings are exhibited, including the commuting square on every wire. -/
theorem present_unnumbered [Fintype E] (G : S.Net le) :
    ∃ (v : Fin (Fintype.card E) ≃ E) (D : (S.frame v).Graph le)
      (p : MST.Diagrams.Term S.sig le S.ins S.outs),
      (∀ s,S.snkBack v (D.wire.toFun s)=G.wire (S.srcBack v s)) ∧
      Nonempty (Frame.Network.Presents D p) := by
  obtain ⟨v,D,h⟩ := G.exists_numbered
  obtain ⟨p,hp⟩ := Frame.Network.diagram_of_graph D
  exact ⟨v,D,p,h,hp⟩
end MST.Ports.Interfaces.Net
