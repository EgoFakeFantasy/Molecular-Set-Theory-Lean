import MST.DiagramSyntax
import MSTMath.Journal
import Mathlib.Logic.Equiv.Fin.Basic
namespace MST.Wires
universe u
variable {A R T : Type u}

/-- Open linear wiring: inputs and the outputs of event vertices supply each
event input or final boundary position exactly once. -/
abbrev Open (X Y Eo Ei : Type) := X ⊕ Eo ≃ Y ⊕ Ei

def shuffle (Y U Z : Type) : (Y ⊕ U) ⊕ Z ≃ (Y ⊕ Z) ⊕ U :=
  ((Equiv.sumAssoc ..).trans ((Equiv.refl _).sumCongr (Equiv.sumComm U Z))).trans (Equiv.sumAssoc ..).symm

def series {X Y Z A B C D : Type} (f : Open X Y A B) (g : Open Y Z C D) :
    Open X Z (A ⊕ C) (B ⊕ D) :=
  (Equiv.sumAssoc ..).symm |>.trans (f.sumCongr (Equiv.refl _)) |>.trans (shuffle ..)
    |>.trans (g.sumCongr (Equiv.refl _)) |>.trans (shuffle ..) |>.trans (Equiv.sumAssoc ..)

def parallel {X Y U V A B C D : Type} (f : Open X Y A B) (g : Open U V C D) :
    Open (X ⊕ U) (Y ⊕ V) (A ⊕ C) (B ⊕ D) :=
  (Equiv.sumSumSumComm ..).trans (f.sumCongr g) |>.trans (Equiv.sumSumSumComm ..)

abbrev endPos (w : List (A × T)) := Fin w.length
def splitPos (a b : List (A × T)) : endPos (a++b) ≃ endPos a ⊕ endPos b :=
  (finCongr (List.length_append ..)).trans finSumFinEquiv.symm

def liftPorts {X Y X' Y' A B A' B' : Type} (f : Open X Y A B)
    (a : X' ≃ X) (b : Y ≃ Y') (e : A' ≃ A) (k : B ≃ B') : Open X' Y' A' B' :=
  (a.sumCongr e).trans f |>.trans (b.sumCongr k)

def nonePorts (x : PEmpty → Type) : (Σ e, x e) ≃ Empty :=
  { toFun := fun i => PEmpty.elim i.1
    invFun := fun j => Empty.elim j
    left_inv := fun i => PEmpty.elim i.1
    right_inv := fun j => Empty.elim j }

def solo {a b : Type} : Open a b b a := Equiv.sumComm ..
def unitSlots (x : PUnit → Type) : (Σ e, x e) ≃ x PUnit.unit :=
  ⟨fun ⟨PUnit.unit,i⟩ => i, Sigma.mk PUnit.unit, fun ⟨PUnit.unit,_⟩ => rfl,fun _ => rfl⟩

def vacant {a b : Type} (f : a ≃ b) : Open a b Empty Empty := f.sumCongr (Equiv.refl _)

variable {sig : Ports.Signature A R} {le : T → T → Prop}
open MST.Diagrams
local notation "D" => Term sig le
def Occ {a b} : D a b → Type
  | .id _ | .exchange .. | .wait .. => PEmpty
  | .event .. => PUnit
  | .seq x y | .par x y => Occ x ⊕ Occ y

def tag {a b} (p : D a b) : Occ p → R × T := match p with
  | .id _ | .exchange .. | .wait .. => fun e => nomatch e
  | .event r t => fun _ => (r,t)
  | .seq x y | .par x y => Sum.elim (tag x) (tag y)

def Slots (ar : R → List A) {a b} (p : D a b) := (e : Occ p) × Fin (ar (tag p e).1).length
def tensorSplit {a b c d} (x : D a b) (y : D c d) (ar : R → List A) :
    Slots ar (.par x y) ≃ Slots ar x ⊕ Slots ar y := Equiv.sumSigmaDistrib _
def seqSplit {a b c} (x : D a b) (y : D b c) (ar : R → List A) :
    Slots ar (.seq x y) ≃ Slots ar x ⊕ Slots ar y := Equiv.sumSigmaDistrib _

/-- Compositional denotation of raw terms into actual matched ports. Adjacent
wires are composed; no token is introduced for a wait. A scalar still has an
event occurrence even though both of its port collections are empty. -/
def interpret {a b} (p : D a b) :
    Open (endPos a) (endPos b) (Slots sig.outputs p) (Slots sig.inputs p) :=
  match p with
  | .id a => liftPorts (vacant (Equiv.refl _)) (Equiv.refl _) (Equiv.refl _) (nonePorts _) (nonePorts _).symm
  | .wait a h => liftPorts (vacant (finCongr rfl)) (Equiv.refl _) (Equiv.refl _) (nonePorts _) (nonePorts _).symm
  | .exchange a b => liftPorts (vacant (((splitPos a b).trans (Equiv.sumComm ..)).trans (splitPos b a).symm))
      (Equiv.refl _) (Equiv.refl _) (nonePorts _) (nonePorts _).symm
  | .event r t =>
    liftPorts solo (finCongr (List.length_map ..)) (finCongr (List.length_map ..).symm)
      (unitSlots (fun _ => Fin (sig.outputs r).length)) (unitSlots (fun _ => Fin (sig.inputs r).length)).symm
  | .seq x y => liftPorts (series (interpret x) (interpret y)) (Equiv.refl _) (Equiv.refl _)
      (seqSplit x y _) (seqSplit x y _).symm
  | .par x y => liftPorts (parallel (interpret x) (interpret y)) (splitPos ..) (splitPos ..).symm
      (tensorSplit x y _) (tensorSplit x y _).symm

end MST.Wires
