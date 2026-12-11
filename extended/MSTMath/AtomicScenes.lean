import MSTMath.Scenes
namespace MST.Wires.Scene
open MST.Diagrams
universe u v
variable {A R T : Type u} {sig : Ports.Signature A R} {le : T → T → Prop} {X : Type v}
variable {a b : Word A T}
local notation "D" => Term sig le
def fromList {n} (l : List X) (h : l.length=n) : Fin n → X := fun i => l[i.val]'(h ▸ i.isLt)
theorem lists_fromList {n} (l : List X) (h : l.length=n) : List.ofFn (fromList l h)=l := by
  cases h; apply List.ofFn_getElem
theorem read_cast {n m} (f : Fin n → X) (h:m=n) :
    List.ofFn (fun i => f (Fin.cast h i)) = List.ofFn f := by cases h; rfl
def trivScene (a : Word A T) (x : endPos a → X) : Scene (Term.id (sig:=sig) (le:=le) a) X :=
  ⟨x,x,(fun ⟨e,_⟩=>nomatch e),(fun ⟨e,_⟩=>nomatch e),by rintro (i|⟨e,i⟩); rfl; exact nomatch e⟩
def waitScene (a : A) {t u : T} (h : le t u) (x : Fin 1→X) : Scene (Term.wait (sig:=sig) a h) X :=
  ⟨x,x,(fun ⟨e,_⟩=>nomatch e),(fun ⟨e,_⟩=>nomatch e),by rintro (i|⟨e,i⟩); rfl; exact nomatch e⟩
def swapScene (a b : Word A T) (x:endPos a→X) (y:endPos b→X) : Scene (Term.exchange (sig:=sig) (le:=le) a b) X where
  ix := joinEnd a b x y
  ox := joinEnd b a y x
  produced := fun ⟨e,_⟩=>nomatch e
  consumed := fun ⟨e,_⟩=>nomatch e
  ok := by
    rintro (i|⟨e,i⟩); swap; exact nomatch e
    obtain ⟨k,rfl⟩ := (splitPos a b).symm.surjective i
    change Sum.elim x y (splitPos a b _) = Sum.elim y x (splitPos b a ((splitPos b a).symm ((Equiv.sumComm _ _) (splitPos a b _))))
    simp only [Equiv.refl_apply,Equiv.apply_symm_apply]; cases k <;> rfl
def soloScene (r : R) (t : T) (x : Fin (sig.inputs r).length→X) (y : Fin (sig.outputs r).length→X) :
    Scene (Term.event (sig:=sig) (le:=le) r t) X where
  ix i := x (Fin.cast (List.length_map ..) i)
  ox i := y (Fin.cast (List.length_map ..) i)
  produced := fun ⟨_,i⟩ => y i
  consumed := fun ⟨_,i⟩ => x i
  ok := by rintro (i|⟨⟨⟩,i⟩) <;> rfl

@[simp] theorem trivBag (a : Word A T) (x : endPos a→X) : (trivScene (sig:=sig) (le:=le) a x).bag=0 := rfl
@[simp] theorem waitBag (a : A) {t u : T} (h : le t u) (x : Fin 1→X) : (waitScene (sig:=sig) a h x).bag=0 := rfl
@[simp] theorem swapBag (a b : Word A T) (x:endPos a→X) (y:endPos b→X) : (swapScene (sig:=sig) (le:=le) a b x y).bag=0 := rfl
@[simp] theorem soloBag (r:R) (t:T) (x : Fin (sig.inputs r).length→X) (y : Fin (sig.outputs r).length→X) :
    (soloScene (le:=le) r t x y).bag={⟨r,t,List.ofFn x,List.ofFn y⟩} := rfl
def gives {p : D a b} (s : Scene p X) (x y : List X) (v : Bag R T X) : Prop :=
  x=List.ofFn s.ix ∧ y=List.ofFn s.ox ∧ v=s.bag

/-- Every accepted colored journal is a literal coloring of the interpreted
wire bijection. No assumptions about the proposed color names are needed. -/
theorem actual {p : D a b} {x y : List X} {v} (h : traceTest p x y v) :
    ∃ s : Scene p X, s.gives x y v := by
  induction p generalizing x y v with
  | id a =>
    obtain ⟨h,rfl,rfl⟩ := h
    exact ⟨trivScene a (fromList _ h),(lists_fromList _ h).symm,(lists_fromList _ h).symm,rfl⟩
  | wait a g =>
    obtain ⟨h,rfl,rfl⟩ := h
    exact ⟨waitScene a g (fromList _ h),(lists_fromList _ h).symm,(lists_fromList _ h).symm,rfl⟩
  | event r t =>
    obtain ⟨h,k,rfl⟩ := h
    let s := soloScene (le:=le) r t (fromList x h) (fromList y k)
    refine ⟨s,?_,?_,?_⟩
    · exact (lists_fromList _ h).symm.trans (read_cast _ _).symm
    · exact (lists_fromList _ k).symm.trans (read_cast _ _).symm
    · simp [s,lists_fromList]
  | exchange a b =>
    obtain ⟨x,y,h,k,rfl,rfl,rfl⟩ := h
    let s := swapScene (sig:=sig) (le:=le) a b (fromList x h) (fromList y k)
    refine ⟨s,?_,?_,rfl⟩ <;> simp only [s,swapScene,list_join,lists_fromList]
  | seq p q ih jh =>
    obtain ⟨_,_,_,h,k,rfl⟩ := h
    obtain ⟨s,rfl,rfl,rfl⟩ := ih h
    obtain ⟨t,meet,rfl,rfl⟩ := jh k
    exact ⟨seriesScene s t (List.ofFn_injective meet),rfl,rfl,(bag_series ..).symm⟩
  | par p q ih jh =>
    obtain ⟨_,_,_,_,_,_,h,k,rfl,rfl,rfl⟩ := h
    obtain ⟨s,rfl,rfl,rfl⟩ := ih h
    obtain ⟨t,rfl,rfl,rfl⟩ := jh k
    exact ⟨parallelScene s t,(list_join ..).symm,(list_join ..).symm,(bag_parallel ..).symm⟩
end MST.Wires.Scene
