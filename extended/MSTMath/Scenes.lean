import MSTMath.ColoredGraph
namespace MST.Wires
open MST.Diagrams
universe u v
variable {A R T : Type u} {sig : Ports.Signature A R} {le : T → T → Prop} {X : Type v}
variable {a b c d : Word A T}
structure Scene (p : Term sig le a b) (X : Type v) where
  ix : endPos a → X
  ox : endPos b → X
  produced : Slots sig.outputs p → X
  consumed : Slots sig.inputs p → X
  ok : Traces (r:=Eq) (interpret p) ix ox produced consumed
namespace Scene
variable {p : Term sig le a b}
def src (s : Scene p X) : Src p → X := Sum.elim s.ix s.produced
def snk (s : Scene p X) : Snk p → X := Sum.elim s.ox s.consumed
theorem read_snk (s : Scene p X) (i : Snk p) : seen p s.src i = s.snk i := by
  have h := s.ok ((interpret p).symm i)
  simpa only [seen,src,snk,Equiv.apply_symm_apply] using h
def mark (s : Scene p X) (e : Occ p) : Mark R T X :=
  ⟨(tag p e).1,(tag p e).2,List.ofFn (fun i => s.consumed ⟨e,i⟩),List.ofFn (fun i => s.produced ⟨e,i⟩)⟩
def bag (s : Scene p X) := @bagOf _ _ (finiteOcc p) s.mark
theorem marks_eq (s : Scene p X) : marks p s.src = s.bag := by
  apply congrArg (fun f => @bagOf _ _ (finiteOcc p) f); funext e
  simp only [eventMark,mark,s.read_snk]; rfl
theorem outputs_eq (s : Scene p X) : outputs p s.src = List.ofFn s.ox := by
  simp only [outputs,s.read_snk]; rfl
theorem run_unique (s t : Scene p X) (i:s.ix=t.ix) (o:s.produced=t.produced) : s=t := by
  have eq : s.src=t.src := by simp [src,i,o]
  have target : s.snk=t.snk := funext fun k => (s.read_snk k).symm.trans ((congrArg (fun f=>seen p f k) eq).trans (t.read_snk k))
  have a : s.ox=t.ox := funext fun k => congrFun target (.inl k)
  have b : s.consumed=t.consumed := funext fun k => congrFun target (.inr k)
  cases s; cases t; congr
def run (p : Term sig le a b) (i:endPos a → X) (o:Slots sig.outputs p→X) : Scene p X :=
  let src := Sum.elim i o
  let snk := seen p src
  ⟨i,fun k=>snk (.inl k),o,fun k=>snk (.inr k),by
    intro k; have h : Sum.elim (fun i=>snk (.inl i)) (fun i=>snk (.inr i)) = snk := funext fun j => by cases j <;> rfl
    rw [h]; exact (congrArg src ((interpret p).symm_apply_apply k)).symm⟩
def joinEnd (w z : Word A T) (i:endPos w → X) (j:endPos z → X) := Sum.elim i j ∘ splitPos w z
theorem list_join (w z : Word A T) (i:endPos w → X) (j:endPos z → X) :
    List.ofFn (joinEnd w z i j) = List.ofFn i ++ List.ofFn j := by
  apply List.ext_getElem
  · simp
  · intro n hl hr
    by_cases h : n<w.length
    · rw [List.getElem_append_left (by simpa using h)]
      simp only [List.getElem_ofFn]
      change Sum.elim i j (finSumFinEquiv.symm ⟨n,_⟩) = _
      rw [show (⟨n,_⟩ : Fin (w.length+z.length)) = finSumFinEquiv (.inl ⟨n,h⟩) by apply Fin.ext; rfl,Equiv.symm_apply_apply]; rfl
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn,List.length_ofFn]
      change Sum.elim i j (finSumFinEquiv.symm ⟨n,_⟩) = _
      have hn : n < w.length+z.length := by simpa [endPos] using hl
      rw [show (⟨n,_⟩ : Fin (w.length+z.length)) = finSumFinEquiv (.inr ⟨n-w.length,by omega⟩) by apply Fin.ext; change n=w.length+(n-w.length); omega,Equiv.symm_apply_apply]; rfl
theorem bag_sum {E F K : Type*} [Fintype E] [Fintype F] (f : E ⊕ F → K) :
    bagOf f = bagOf (f ∘ Sum.inl) + bagOf (f ∘ Sum.inr) := by
  change Multiset.map f ((Multiset.map Sum.inl Finset.univ.val)+(Multiset.map Sum.inr Finset.univ.val))=_
  simp [bagOf,Multiset.map_add,Multiset.map_map]
def seriesScene {l : Term sig le a b} {r : Term sig le b c} (s : Scene l X) (t : Scene r X) (meet : s.ox=t.ix) :
    Scene (.seq l r) X where
  ix := s.ix
  ox := t.ox
  produced := Sum.elim s.produced t.produced ∘ seqSplit l r _
  consumed := Sum.elim s.consumed t.consumed ∘ seqSplit l r _
  ok := by
    have Z := s.ok; rw [meet] at Z
    simpa [interpret] using
      traces_lift (traces_series (r:=Eq) Eq.trans Z t.ok) (Equiv.refl _) (Equiv.refl _) (seqSplit l r _) (seqSplit l r _).symm
def parallelScene {l : Term sig le a b} {r : Term sig le c d} (s : Scene l X) (t : Scene r X) :
    Scene (.par l r) X where
  ix := joinEnd a c s.ix t.ix
  ox := joinEnd b d s.ox t.ox
  produced := Sum.elim s.produced t.produced ∘ tensorSplit l r _
  consumed := Sum.elim s.consumed t.consumed ∘ tensorSplit l r _
  ok := traces_lift (traces_parallel s.ok t.ok) (splitPos ..) (splitPos ..).symm (tensorSplit l r _) (tensorSplit l r _).symm
theorem bag_series {l : Term sig le a b} {r : Term sig le b c} (s : Scene l X) (t : Scene r X) (h:s.ox=t.ix) :
    (seriesScene s t h).bag = s.bag + t.bag := by
  letI := finiteOcc l; letI := finiteOcc r
  exact bag_sum (seriesScene s t h).mark
theorem bag_parallel {l : Term sig le a b} {r : Term sig le c d} (s : Scene l X) (t : Scene r X) :
    (parallelScene s t).bag = s.bag + t.bag := by
  letI := finiteOcc l; letI := finiteOcc r
  exact bag_sum (parallelScene s t).mark
end Scene
end MST.Wires
