import MSTMath.AtomicScenes
namespace MST.Wires.Scene
open MST.Diagrams
universe u v
variable {A R T : Type u} {sig : Ports.Signature A R} {le : T → T → Prop} {X : Type v}
variable {a b : Word A T}
theorem split_join (a b : Word A T) (x : endPos (a++b)→X) :
    joinEnd a b (fun i=>x ((splitPos a b).symm (.inl i))) (fun i=>x ((splitPos a b).symm (.inr i)))=x := by
  funext i; obtain ⟨j,rfl⟩ := (splitPos a b).symm.surjective i
  simp only [joinEnd,Function.comp_apply,Equiv.apply_symm_apply]; cases j <;> rfl

/-- Conversely every actual wire coloring gives an accepted raw-term test,
with exactly its physical ordered ports and its multiset of occurrences. -/
theorem test_of_scene {p : Term sig le a b} (s : Scene p X) :
    traceTest p (List.ofFn s.ix) (List.ofFn s.ox) s.bag := by
  induction p with
  | id a =>
    let u := trivScene (sig:=sig) (le:=le) a s.ix
    have eq : s=u := run_unique _ _ rfl (funext fun ⟨e,_⟩=>nomatch e)
    rw [eq]; exact ⟨List.length_ofFn,rfl,rfl⟩
  | wait a w =>
    let u := waitScene (sig:=sig) a w s.ix
    have eq : s=u := run_unique _ _ rfl (funext fun ⟨e,_⟩=>nomatch e)
    rw [eq]; exact ⟨List.length_ofFn,rfl,rfl⟩
  | exchange a b =>
    let x := fun i => s.ix ((splitPos a b).symm (.inl i))
    let y := fun i => s.ix ((splitPos a b).symm (.inr i))
    let u := swapScene (sig:=sig) (le:=le) a b x y
    have eq : u=s := run_unique _ _ (split_join ..) (funext fun ⟨e,_⟩=>nomatch e)
    rw [←eq]; exact ⟨_,_,List.length_ofFn,List.length_ofFn,list_join a b x y,list_join b a y x,rfl⟩
  | event r t =>
    let x := fun i : Fin (sig.inputs r).length => s.ix (Fin.cast (List.length_map ..).symm i)
    let y := fun i : Fin (sig.outputs r).length => s.produced ⟨PUnit.unit,i⟩
    let u := soloScene (le:=le) r t x y
    have eq : u=s := run_unique _ _ rfl (funext fun ⟨⟨⟩,i⟩=>rfl)
    rw [←eq]
    change (List.ofFn _).length=_ ∧ (List.ofFn _).length=_ ∧ _=_
    refine ⟨(List.length_ofFn).trans (List.length_map ..),(List.length_ofFn).trans (List.length_map ..),?_⟩
    have hx : List.ofFn u.ix = List.ofFn x := read_cast x (List.length_map ..)
    have hy : List.ofFn u.ox = List.ofFn y := read_cast y (List.length_map ..)
    rw [hx,hy]; exact soloBag ..
  | seq l r il ir =>
    let sl := run l s.ix (fun ⟨e,i⟩=>s.produced ⟨.inl e,i⟩)
    let sr := run r sl.ox (fun ⟨e,i⟩=>s.produced ⟨.inr e,i⟩)
    let u := seriesScene sl sr rfl
    have eq : u=s := run_unique _ _ rfl (by funext ⟨e,i⟩; cases e <;> rfl)
    rw [←eq]; exact ⟨List.ofFn sl.ox,sl.bag,sr.bag,il sl,ir sr,bag_series ..⟩
  | @par a b c d l r il ir =>
    let sl := run l (fun i=>s.ix ((splitPos a c).symm (.inl i))) (fun ⟨e,i⟩=>s.produced ⟨.inl e,i⟩)
    let sr := run r (fun i=>s.ix ((splitPos a c).symm (.inr i))) (fun ⟨e,i⟩=>s.produced ⟨.inr e,i⟩)
    let u := parallelScene sl sr
    have eq : u=s := run_unique _ _ (split_join ..) (by funext ⟨e,i⟩; cases e <;> rfl)
    rw [←eq]; exact ⟨_,_,_,_,_,_,il sl,ir sr,list_join ..,list_join ..,bag_parallel ..⟩

end MST.Wires.Scene

namespace MST.Wires
open MST.Diagrams
universe u
variable {A R T : Type u} {sig : Ports.Signature A R} {le : T → T → Prop}
variable {a b : Word A T} {p q : Term sig le a b}
/-- The soundness implication of T2 for the original raw syntax and actual
port graph isomorphism. Distinct actual source ports color themselves, the
equational invariant yields a matching scene, and multiplicity-sensitive
event matching recovers the boundary-fixing vertex/wire isomorphism. -/
theorem T2_sound {lr lt} (h : Eqn lr lt p q) : Nonempty (GraphIso p q) := by
  let s : Scene p (Src p) := Scene.run p Sum.inl Sum.inr
  have H := s.test_of_scene
  rw [test_invariant h] at H
  obtain ⟨t,hi,ho,hb⟩ := Scene.actual H
  have src : s.src=id := by funext i; cases i <;> rfl
  apply graphIso_of_coloring t.src
  · exact hi
  · rw [←src,s.outputs_eq,t.outputs_eq]; exact ho
  · rw [←src,s.marks_eq,t.marks_eq]; exact hb
end MST.Wires
