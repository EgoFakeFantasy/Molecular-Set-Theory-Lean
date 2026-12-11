import MSTMath.GraphUniversal
import MST.TableSemantics

/-! The finite-table interpretation on *unnumbered* physical networks.
No schedule or choice of term is an input to the state functor. -/
noncomputable section
namespace MST.Diagrams.Tables
open MST.Wires
universe u v w z
variable {A R T : Type u} {K : A → Type v}
variable (S : Ports.Signature A R) (le : T → T → Prop) (D : Inputs K S T)
variable (lr : ∀ t, le t t) (lt : ∀ {s t u}, le s t → le t u → le s u)
variable {a b : Word A T}

abbrev networks : Cat (Word A T) where
  Hom := Web.Arrow S le
  id := (Web.evaluate lr lt S).idn
  comp := (Web.evaluate lr lt S).comp
  id_comp := (Web.laws lr lt S).left
  comp_id := (Web.laws lr lt S).right
  assoc := (Web.laws lr lt S).assoc

def physical : Act (networks S le lr lt) where
  carrier := Tuple K
  map f := Web.extend lr lt (ops S le D) f
  map_id w x := congrFun ((Web.extend_preserves lr lt _ (laws S le D lr lt)).idn w) x
  map_comp f g x := congrFun ((Web.extend_preserves lr lt _ (laws S le D lr lt)).comp f g) x

theorem realization (p : Term S le a b) :
    (physical S le D lr lt).map (Web.draw lr lt p) = (ops S le D).run p :=
  Web.extend_draw lr lt _ (laws S le D lr lt) p

variable {J : Word A T → Type w}
variable {V : {a : Word A T} → J a → Type z}
variable (o : (a : Word A T) → (j : J a) → Tuple K a → V j)

def observed : Act (networks S le lr lt) :=
  Future.quotient (physical S le D lr lt) (Lab:=J) (Val:=V) o

def project : NatMap (physical S le D lr lt) (observed S le D lr lt o) :=
  Future.project (physical S le D lr lt) (Lab:=J) (Val:=V) o

theorem finite_observed (catalogue : ∀ s, List (K s)) (all : ∀ s x, x ∈ catalogue s)
    (q : (observed S le D lr lt o).carrier a) :
    q ∈ (enumerate catalogue a).map ((project S le D lr lt o).app a) := by
  obtain ⟨x,rfl⟩ := Future.project_onto (physical S le D lr lt) (Lab:=J) (Val:=V) o a q
  exact List.mem_map.2 ⟨x,enumerate_exact catalogue all x,rfl⟩

def reconstruct (a : Word A T) :
    Iso (Coend.L (observed S le D lr lt o) (Yoneda.y (networks S le lr lt) a))
      ((observed S le D lr lt o).carrier a) :=
  Coend.repIso (observed S le D lr lt o) a

theorem reconstruct_map (f : Web.Arrow S le a b)
    (x : Coend.L (observed S le D lr lt o) (Yoneda.y (networks S le lr lt) a)) :
    (reconstruct S le D lr lt o b).toFun
      (Coend.map _ _ (Yoneda.arrow (networks S le lr lt) (a:=a) (b:=b) f) x) =
    (observed S le D lr lt o).map f ((reconstruct S le D lr lt o a).toFun x) :=
  Coend.rep_natural (observed S le D lr lt o) f x
end MST.Diagrams.Tables
end
