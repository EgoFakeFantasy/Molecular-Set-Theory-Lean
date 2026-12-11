import MSTMath.Unnumbered
import MSTMath.TraceSemantics
import Mathlib.Data.Multiset.Filter
noncomputable section
namespace MST.Wires
open MST.Diagrams
universe u v
variable {A R T : Type u} {sig : Ports.Signature A R} {le : T → T → Prop}
variable {a b : Word A T} {p q : Term sig le a b}
def slotMap (ar : R → List A) (e : Occ p ≃ Occ q) (he : ∀ i,tag p i=tag q (e i)) :
    Slots ar p ≃ Slots ar q :=
  Equiv.sigmaCongr e (fun i => finCongr (by rw [he i]))
def portMap (ar : R → List A) (e : Occ p ≃ Occ q) (he : ∀ i,tag p i=tag q (e i))
    (U : Type) := (Equiv.refl U).sumCongr (slotMap ar e he)
/-- Literal graph isomorphism. Boundaries are fixed, every port index is
unchanged, and isolated occurrences are carried by the event bijection. -/
structure GraphIso (p q : Term sig le a b) where
  vertex : Occ p ≃ Occ q
  labels : ∀ i, tag p i=tag q (vertex i)
  wires : ∀ i, interpret q (portMap sig.outputs vertex labels (endPos a) i) =
    portMap sig.inputs vertex labels (endPos b) (interpret p i)

abbrev Src (p : Term sig le a b) := endPos a ⊕ Slots sig.outputs p
abbrev Snk (p : Term sig le a b) := endPos b ⊕ Slots sig.inputs p
variable {X : Type v}
def seen (p : Term sig le a b) (c : Src p → X) (u : Snk p) := c ((interpret p).symm u)
def inputs (p : Term sig le a b) (c : Src p → X) := List.ofFn (fun i : endPos a => c (.inl i))
def outputs (p : Term sig le a b) (c : Src p → X) := List.ofFn (fun i : endPos b => seen p c (.inl i))
def eventMark (p : Term sig le a b) (c : Src p → X) (e : Occ p) : Mark R T X :=
  ⟨(tag p e).1,(tag p e).2,
   List.ofFn (fun i : Fin (sig.inputs (tag p e).1).length => seen p c (.inr ⟨e,i⟩)),
   List.ofFn (fun i : Fin (sig.outputs (tag p e).1).length => c (.inr ⟨e,i⟩))⟩
def bagOf {E K : Type*} [Fintype E] (f:E→K) := Finset.univ.val.map f
def marks (p : Term sig le a b) (c : Src p → X) := @bagOf _ _ (finiteOcc p) (eventMark p c)

theorem matchBag {E F K : Type*} [Fintype E] [Fintype F] (f:E→K) (g:F→K)
    (eqn : bagOf f = bagOf g) : ∃ e : E ≃ F, ∀ i,f i=g (e i) := by
  classical
  have h (k : K) := congrArg (Multiset.count k) eqn
  have card (k : K) : Fintype.card {i // f i=k} = Fintype.card {i // g i=k} := by
    simpa only [Fintype.card_subtype,Finset.card,Finset.filter_val,bagOf,Multiset.count_map,eq_comm] using h k
  let e := fun k => Fintype.equivOfCardEq (card k)
  exact ⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

/-- Equality of the ordered colors on two lists reads back each chosen port
position, including across the necessary cast of finite arities. -/
theorem sameList {m n : Nat} {f : Fin m→X} {g : Fin n→X}
    (h : List.ofFn f=List.ofFn g) (i : Fin m) (j : Fin n) (ij : i.val=j.val) : f i=g j := by
  have mn : m=n := by simpa using congrArg List.length h
  subst n
  have eq := List.ofFn_injective h
  exact (congrFun eq i).trans (congrArg g (Fin.ext ij))

theorem graphIso_of_coloring (c : Src q → Src p)
    (hi : inputs p id = inputs q c) (ho : outputs p id = outputs q c)
    (h : marks p id = marks q c) : Nonempty (GraphIso p q) := by
  letI := finiteOcc p
  letI := finiteOcc q
  obtain ⟨e,he⟩ := matchBag (eventMark p id) (eventMark q c) h
  have tags (i) : tag p i=tag q (e i) :=
    Prod.ext (congrArg Mark.tag (he i)) (congrArg Mark.clock (he i))
  have src (i) : c (portMap sig.outputs e tags (endPos a) i) = i := by
    rcases i with i|⟨k,i⟩
    · exact (sameList hi i i rfl).symm
    · exact (sameList (congrArg Mark.outs (he k)) i _ rfl).symm
  have snk (i) : seen q c (portMap sig.inputs e tags (endPos b) i) = (interpret p).symm i := by
    rcases i with i|⟨k,i⟩
    · exact (sameList ho i i rfl).symm
    · exact (sameList (congrArg Mark.ins (he k)) i _ rfl).symm
  refine ⟨⟨e,tags,?_⟩⟩; intro i
  let v := portMap sig.outputs e tags (endPos a)
  have inject : Function.Injective c := by
    intro s t; obtain ⟨x,rfl⟩ := v.surjective s; obtain ⟨y,rfl⟩ := v.surjective t
    intro h; have : x=y := (src x).symm.trans (h.trans (src y)); exact congrArg v this
  apply (interpret q).symm.injective
  rw [Equiv.symm_apply_apply]
  apply inject
  exact (src i).trans ((Equiv.symm_apply_apply _ _).symm.trans (snk (interpret p i)).symm)
end MST.Wires
