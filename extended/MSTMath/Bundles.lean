import MSTMath.GraphSoundness
namespace MST.Wires
open MST.Diagrams
universe u v
variable {A R T : Type u} (sig : Ports.Signature A R) (le : T → T → Prop) {X : Type v}
/-- A typed raw term realizing exactly a given interface recoloring and the
given multiset of labeled, port-ordered events. -/
def Builds (u v : Word A T) (i o : List X) (m : Bag R T X) :=
  ∃ p : Term sig le u v, traceTest p i o m
namespace Builds
variable {sig le}
theorem cast {u v u' v' : Word A T} {x y : List X} {m} (h : Builds sig le u v x y m)
    (hu : u=u') (hv : v=v') : Builds sig le u' v' x y m := hu ▸ hv ▸ h
theorem seq {u v w : Word A T} {x y z : List X} {m n}
    (p : Builds sig le u v x y m) (q : Builds sig le v w y z n) : Builds sig le u w x z (m+n) :=
  let ⟨a,ha⟩:=p; let ⟨b,hb⟩:=q; ⟨.seq a b,y,m,n,ha,hb,rfl⟩
theorem par {u v u' v' : Word A T} {x y x' y' : List X} {m n}
    (p : Builds sig le u v x y m) (q : Builds sig le u' v' x' y' n) :
    Builds sig le (u++u') (v++v') (x++x') (y++y') (m+n) :=
  let ⟨a,ha⟩:=p; let ⟨b,hb⟩:=q; ⟨.par a b,_,_,_,_,_,_,ha,hb,rfl,rfl,rfl⟩
theorem same (u : Word A T) (x : List X) (h : x.length=u.length) :
    Builds sig le u u x x 0 := ⟨.id u,h,rfl,rfl⟩
theorem swap (u v : Word A T) (x y : List X) (h : x.length=u.length) (k:y.length=v.length) :
    Builds sig le (u++v) (v++u) (x++y) (y++x) 0 :=
  ⟨.exchange u v,x,y,h,k,rfl,rfl,rfl⟩
/-- No ambient permutation generator is assumed: adjacent swaps are built
from the raw exchange of singleton interfaces, tensored with spectators. -/
theorem permute (label : X → A × T) {x y : List X} (h:x.Perm y) :
    Builds sig le (x.map label) (y.map label) x y 0 := by
  induction h with
  | nil => exact same [] [] rfl
  | cons a _ ih => simpa using par (le:=le) (sig:=sig) (same [label a] [a] rfl) ih
  | swap a b l =>
    simpa using par (sig:=sig) (le:=le) (swap [label b] [label a] [b] [a] rfl rfl) (same (l.map label) l (List.length_map ..).symm)
  | trans _ _ ih jh => simpa using seq ih jh
/-- Delay a finite ordered bundle on its actual wires, independently and
without passing a wait through an event. -/
theorem waiting (u v : X→A×T) (x : List X)
    (h : ∀ i ∈ x,(u i).1=(v i).1 ∧ le (u i).2 (v i).2) :
    Builds sig le (x.map u) (x.map v) x x 0 := by
  induction x with
  | nil => exact same [] [] rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have hs : Builds sig le [u a] [v a] [a] [a] 0 := by
      let t : Term sig le [((u a).1,(u a).2)] [((u a).1,(v a).2)] := .wait _ ha.2
      have one : Builds sig le [u a] [((u a).1,(v a).2)] [a] [a] 0 := ⟨t,rfl,rfl,rfl⟩
      exact one.cast rfl (by rw [ha.1])
    simpa using par hs (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))
end Builds
end MST.Wires
