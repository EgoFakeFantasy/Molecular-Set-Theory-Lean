import MSTMath.Chronology
import Mathlib.Data.Prod.Lex
noncomputable section
namespace MST.Ports
open MST.IdentityChains

/-- Any finite directed acyclic graph admits the actual bijective topological
numbering used by the finite-port frame. The proof counts predecessors and
breaks equal ranks by a separate finite enumeration. -/
theorem number_DAG {E : Type*} [Fintype E] (edge : E → E → Prop)
    (acyclic : ∀ x, ¬Relation.TransGen edge x x) :
    ∃ label : E ≃ Fin (Fintype.card E), ∀ {x y}, edge x y → label x < label y := by
  classical
  let pred := fun x => Finset.univ.filter (fun y => Relation.TransGen edge y x)
  have mono {x y} (e : edge x y) : (pred x).card < (pred y).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.2
    constructor
    · intro z hz; have hz' : Relation.TransGen edge z x := (Finset.mem_filter.1 hz).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,hz'.tail e⟩
    · intro eq
      have h : x ∈ pred y := Finset.mem_filter.2 ⟨Finset.mem_univ _,.single e⟩
      rw [←eq] at h; exact acyclic x (Finset.mem_filter.1 h).2
  let other := Fintype.equivFin E
  let key := fun e => toLex ((pred e).card,other e)
  letI : LinearOrder E := LinearOrder.lift' key (by
    intro x y h; apply other.injective; exact congrArg (fun k => (ofLex k).2) h)
  let ord := (Fintype.orderIsoFinOfCardEq E rfl).symm
  refine ⟨ord.toEquiv,fun {x y} e => ord.strictMono ?_⟩
  change key x < key y
  exact Prod.Lex.toLex_lt_toLex.2 (.inl (mono e))

namespace Frame
universe u v
variable {A R T : Type u} {F : Frame A R T} {le : T → T → Prop} (D : F.Graph le) (r : F.Retention)
abbrev Origins := {s : F.Src // (lines D r).parent s = none}
def origin (s : F.Src) : Origins D r := ⟨((lines D r).code s).1,(lines D r).origin_is_root _⟩
theorem origin_self (x : Origins D r) : origin D r x.val = x := by
  apply Subtype.ext
  change ((lines D r).code x.val).1 = x.val
  rw [(lines D r).code_none x.property]

/-- A run may use any label set, but labels cannot be reused at distinct births. -/
structure Run (N : Type v) where
  name : F.Src → N
  carry : ∀ {s t}, parent D r s = some t → name s = name t
  distinctBirths : Function.Injective (fun x : Origins D r => name x.val)

namespace Run
variable {D r} {N : Type v} (a : Run D r N)
theorem at_origin (s : F.Src) : a.name s = a.name (origin D r s).val :=
  (lines D r).constant_root a.name a.carry s

def names : Origins D r ≃ Set.range a.name :=
  Equiv.ofBijective (fun x => (⟨a.name x.val, x.val,rfl⟩ : Set.range a.name))
    ⟨fun _ _ h => a.distinctBirths (congrArg Subtype.val h),by
      rintro ⟨_,s,rfl⟩; exact ⟨origin D r s,Subtype.ext (a.at_origin s).symm⟩⟩

variable {N' : Type*} (b : Run D r N')
def rename := a.names.symm.trans b.names
theorem rename_at (s : F.Src) :
    a.rename b (⟨a.name s,s,rfl⟩ : Set.range a.name) = (⟨b.name s,s,rfl⟩ : Set.range b.name) := by
  have h : (⟨a.name s,s,rfl⟩ : Set.range a.name) = a.names (origin D r s) := Subtype.ext (a.at_origin s)
  rw [h]; change b.names (a.names.symm (a.names _)) = _; rw [Equiv.symm_apply_apply]
  exact Subtype.ext (b.at_origin s).symm

end Run
def actual {Old : Type u} {«given» : Fin F.ins.length → Old} (inj : Function.Injective «given») :
    Run D r (Old ⊕ ((v : F.E) × F.Output v)) where
  name := label D r «given»
  carry h := label_continues D r «given» h
  distinctBirths := by
    intro x y h
    have hh := label_inj_origin D r (@inj) h
    rw [(lines D r).code_none x.property,(lines D r).code_none y.property] at hh
    exact Subtype.ext hh
end Frame
end MST.Ports

