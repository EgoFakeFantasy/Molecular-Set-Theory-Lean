import MSTMath.GraphUniversal
noncomputable section
namespace MST.Wires
open MST.Diagrams MST.Diagrams.Free
universe u v
set_option autoImplicit false
variable {A R T : Type u} {S : Ports.Signature A R} {le : T → T → Prop}
variable {lr : ∀ t,le t t} {lt : ∀ {s t u},le s t→le t u→le s u}
variable {a b : Word A T} {p q : Term S le a b}

namespace Web
variable {c d : Word A T}
/-- Transport a physical net's port map along a labeled vertex bijection.
The two boundary orders and all local port numbers are fixed. -/
def rebase (x:Web S le a b) (p:Term S le a b) (e:Iso x (termWeb lr lt p)) :
    Open (endPos a) (endPos b) (Slots S.outputs p) (Slots S.inputs p) :=
  let h := transport (x:=x) (y:=termWeb lr lt p) S.outputs a e.vertex e.labels
  let j := transport (x:=x) (y:=termWeb lr lt p) S.inputs b e.vertex e.labels
  (h.symm.trans x.net.wire).trans j
theorem rebase_eq (x:Web S le a b) (p:Term S le a b) (e:Iso x (termWeb lr lt p)) :
    rebase x p e = interpret p := by
  let h := transport (x:=x) (y:=termWeb lr lt p) S.outputs a e.vertex e.labels
  apply Equiv.ext
  intro i
  obtain ⟨k,rfl⟩ := h.surjective i
  let j := transport (x:=x) (y:=termWeb lr lt p) S.inputs b e.vertex e.labels
  change j (x.net.wire (h.symm (h k))) = _
  rw [Equiv.symm_apply_apply]
  exact (e.wires k).symm

variable (lr : ∀ t,le t t) (lt : ∀ {s t u},le s t→le t u→le s u)
/-- Graph composition uses exactly the given physical wires. After the
exhibited bijections of the summand vertices, the new event set is their
disjoint sum and the only change of wiring is serial splicing. -/
theorem splice (x:Web S le a b) (y:Web S le b c) :
    ∃ (p:Term S le a b) (q:Term S le b c)
      (e:Iso x (termWeb lr lt p)) (j:Iso y (termWeb lr lt q)),
      (evaluate lr lt S).comp x.toArrow y.toArrow = draw lr lt (.seq p q) ∧
      interpret (.seq p q) = liftPorts (series (rebase x p e) (rebase y q j))
        (Equiv.refl _) (Equiv.refl _) (seqSplit p q _) (seqSplit p q _).symm := by
  obtain ⟨p,⟨e⟩⟩ := represent lr lt x
  obtain ⟨q,⟨j⟩⟩ := represent lr lt y
  refine ⟨p,q,e,j,?_,?_⟩
  · rw [arrow_eq.2 ⟨e⟩,arrow_eq.2 ⟨j⟩]; exact draw_seq lr lt p q
  · rw [rebase_eq,rebase_eq]; rfl

/-- The graph tensor keeps the two physical wirings disjoint, with the
left boundary word followed by the right boundary word. -/
theorem juxtapose (x:Web S le a b) (y:Web S le c d) :
    ∃ (p:Term S le a b) (q:Term S le c d)
      (e:Iso x (termWeb lr lt p)) (j:Iso y (termWeb lr lt q)),
      (evaluate lr lt S).tens x.toArrow y.toArrow = draw lr lt (.par p q) ∧
      interpret (.par p q) = liftPorts (parallel (rebase x p e) (rebase y q j))
        (splitPos ..) (splitPos ..).symm (tensorSplit p q _) (tensorSplit p q _).symm := by
  obtain ⟨p,⟨e⟩⟩ := represent lr lt x
  obtain ⟨q,⟨j⟩⟩ := represent lr lt y
  refine ⟨p,q,e,j,?_,?_⟩
  · rw [arrow_eq.2 ⟨e⟩,arrow_eq.2 ⟨j⟩]; exact draw_par lr lt p q
  · rw [rebase_eq,rebase_eq]; rfl
end Web
end MST.Wires
