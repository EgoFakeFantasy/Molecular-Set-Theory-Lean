import MSTMath.GraphCompleteness
import MSTMath.DiagramRegressions
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
namespace MST.Wires
open MST.Diagrams MST.Diagrams.Free
universe u v
set_option autoImplicit false
variable {A R T : Type u} {S : Ports.Signature A R} {le : T → T → Prop}
variable {lr : ∀ t,le t t} {lt : ∀ {s t u},le s t→le t u→le s u}
variable {a b : Word A T} {p q : Term S le a b}

@[instance_reducible] def occEq {a b} (p:Term S le a b) : DecidableEq (Occ p) := match p with
  | .id .. | .wait .. | .exchange .. => inferInstanceAs (DecidableEq PEmpty)
  | .event .. => inferInstanceAs (DecidableEq PUnit)
  | .seq x y | .par x y => letI := occEq x; letI := occEq y; inferInstanceAs (DecidableEq (Occ x ⊕ Occ y))

attribute [local instance] finiteOcc occEq
local instance slotEnum (ar : R → List A) (p:Term S le a b) : Fintype (Slots ar p) :=
  inferInstanceAs (Fintype ((e:Occ p) × Fin (ar (tag p e).1).length))
local instance slotEq (ar : R → List A) (p:Term S le a b) : DecidableEq (Slots ar p) :=
  inferInstanceAs (DecidableEq ((e:Occ p) × Fin (ar (tag p e).1).length))
variable [DecidableEq R] [DecidableEq T]
def checkIso (p q:Term S le a b) (v:Occ p ≃ Occ q) : Bool :=
  if h : ∀ i,tag p i=tag q (v i) then
    decide (∀ i, interpret q (portMap S.outputs v h (endPos a) i) =
      portMap S.inputs v h (endPos b) (interpret p i))
  else false
/-- The inputs are already well typed. Only tag and date equality is needed
to compare two given terms; the order certificates are in their syntax. -/
def decideDiagram (p q:Term S le a b) : Bool :=
  decide (∃ v:Occ p ≃ Occ q, checkIso p q v=true)
theorem correct_iso (p q:Term S le a b) :
    decideDiagram p q = true ↔ Nonempty (GraphIso p q) := by
  rw [decideDiagram,decide_eq_true_eq]
  constructor
  · rintro ⟨v,h⟩
    unfold checkIso at h; split at h
    · rename_i e; exact ⟨v,e,of_decide_eq_true h⟩
    · contradiction
  · rintro ⟨v,e,h⟩
    refine ⟨v,?_⟩
    rw [checkIso,dite_eq_left e]; exact decide_eq_true h
theorem decideDiagram_correct (lr : ∀ t,le t t) (lt : ∀ {s t u},le s t→le t u→le s u)
    (p q:Term S le a b) : decideDiagram p q=true ↔ Eqn lr lt p q :=
  (correct_iso p q).trans (T2 lr lt p q).symm
end MST.Wires

namespace MST.Diagrams.Regression
open MST.Wires
def scalarSig : Ports.Signature Unit Bool := ⟨fun _=>[],fun _=>[]⟩
def scalar (r:Bool) (t:Nat) := Term.event (sig:=scalarSig) (le:=Nat.le) r t
def delayed := Term.wait (sig:=scalarSig) () (show 0≤7 from by decide)
def splitDelay := Term.seq (Term.wait (sig:=scalarSig) () (show 0≤3 from by decide))
  (Term.wait () (show 3≤7 from by decide))
#guard decideDiagram delayed splitDelay
#guard !decideDiagram node reversedNode
#guard decideDiagram (.par (scalar true 0) (scalar false 3)) (.par (scalar false 3) (scalar true 0))
#guard !decideDiagram (scalar true 0) (scalar true 3)
#guard !decideDiagram (scalar true 0) (scalar false 0)
#guard !decideDiagram (.par (scalar true 0) (scalar true 0)) (scalar true 0)
end MST.Diagrams.Regression
