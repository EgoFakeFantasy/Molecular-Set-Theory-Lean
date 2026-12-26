import MST.IdentityChains
import MST.Population
namespace MST.Ports
open MST.IdentityChains
universe u
structure Signature (SortName EventName : Type u) where
  inputs : EventName → List SortName
  outputs : EventName → List SortName

/-- Event indices encode one topological enumeration, not a new identification
of graphs. Boundary and local slots remain distinct even when their sorts agree. -/
structure Frame (SortName EventName Time : Type u) where
  sig : Signature SortName EventName
  events : Nat
  tag : Fin events → EventName
  atTime : Fin events → Time
  ins : List (SortName × Time)
  outs : List (SortName × Time)

namespace Frame
variable {A R T : Type u} (F : Frame A R T)
abbrev E := Fin F.events
abbrev Input (v : F.E) := Fin (F.sig.inputs (F.tag v)).length
abbrev Output (v : F.E) := Fin (F.sig.outputs (F.tag v)).length
abbrev Src := Fin F.ins.length ⊕ ((v : F.E) × F.Output v)
abbrev Snk := Fin F.outs.length ⊕ ((v : F.E) × F.Input v)
def srcSort : F.Src → A
  | .inl i => F.ins[i].1
  | .inr ⟨v,j⟩ => (F.sig.outputs (F.tag v))[j]
def snkSort : F.Snk → A
  | .inl i => F.outs[i].1
  | .inr ⟨v,j⟩ => (F.sig.inputs (F.tag v))[j]
def srcTime : F.Src → T
  | .inl i => F.ins[i].2
  | .inr ⟨v,_⟩ => F.atTime v
def snkTime : F.Snk → T
  | .inl i => F.outs[i].2
  | .inr ⟨v,_⟩ => F.atTime v
def born : F.Src → Nat | .inl _ => 0 | .inr ⟨v,_⟩ => v.val+1
def readAt : F.Snk → Nat | .inl _ => F.events+1 | .inr ⟨v,_⟩ => v.val+1

structure Graph (le : T → T → Prop) where
  wire : Iso F.Src F.Snk
  species : ∀ s, F.srcSort s = F.snkSort (wire.toFun s)
  timed : ∀ s, le (F.srcTime s) (F.snkTime (wire.toFun s))
  order : ∀ s, F.born s < F.readAt (wire.toFun s)

structure Retention where
  prev : (v : F.E) → F.Output v → Option (F.Input v)
  inj : ∀ {v j k i}, prev v j = some i → prev v k = some i → j=k
  sameSort : ∀ {v j i}, prev v j = some i → F.srcSort (.inr ⟨v,j⟩) = F.snkSort (.inr ⟨v,i⟩)

variable {F} {le : T → T → Prop} (D : F.Graph le) (r : F.Retention)
def prevSink : F.Src → Option F.Snk
  | .inl _ => none
  | .inr ⟨v,j⟩ => (r.prev v j).map (fun i => .inr ⟨v,i⟩)

theorem prev_exact {s : F.Src} {t : F.Snk} (h : prevSink r s = some t) :
    ∃ v j i, s = .inr ⟨v,j⟩ ∧ t = .inr ⟨v,i⟩ ∧ r.prev v j = some i := by
  cases s with
  | inl a => contradiction
  | inr a =>
    obtain ⟨v,j⟩ := a
    cases e : r.prev v j with
    | none => simp [prevSink,e] at h
    | some i => exact ⟨v,j,i,rfl,(Option.some.inj (by simpa [prevSink,e] using h)).symm,e⟩

def parent (s : F.Src) : Option F.Src := (prevSink r s).map D.wire.invFun

theorem parent_exact {s t} (h : parent D r s = some t) :
    prevSink r s = some (D.wire.toFun t) := by
  cases e : prevSink r s with
  | none => simp [parent,e] at h
  | some y =>
    have he : D.wire.invFun y = t := by simpa [parent,e] using h
    rw [←he,D.wire.rightInv]

theorem parent_cut {s t} (h : parent D r s = some t) : F.readAt (D.wire.toFun t) = F.born s := by
  obtain ⟨v,j,i,hs,ht,_⟩ := prev_exact r (parent_exact D r h)
  rw [hs,ht]; rfl

theorem parent_nocopy {x y z} (h : parent D r x = some z) (j : parent D r y = some z) : x=y := by
  have e1 := parent_exact D r h; have e2 := parent_exact D r j
  obtain ⟨v,i,a,rfl,ht,hr⟩ := prev_exact r e1
  obtain ⟨w,k,b,rfl,hu,hs⟩ := prev_exact r e2
  cases (ht.symm.trans hu); rw [r.inj hr hs]

def lines : Lines F.Src where
  parent := parent D r
  level := F.born
  smaller h := by rw [← parent_cut D r h]; exact D.order _
  noCopy := parent_nocopy D r

theorem origin_sort (s : F.Src) : F.srcSort s = F.srcSort ((lines D r).code s).1 := by
  apply Lines.constant_root
  intro x y e
  obtain ⟨v,j,i,hx,hy,hr⟩ := prev_exact r (parent_exact D r e)
  exact (congrArg F.srcSort hx).trans ((r.sameSort hr).trans ((congrArg F.snkSort hy).symm.trans (D.species y).symm))

/-- Boundary labels embed literally on the left, and genuinely new labels are
the unique unpaired output ports on the right. No ambient infinite supply
of simultaneous molecules is postulated. -/
def label {Old : Type u} («given» : Fin F.ins.length → Old) (s : F.Src) :
    Old ⊕ ((v : F.E) × F.Output v) :=
  ((lines D r).code s).1.map «given» id

theorem label_input {Old : Type u} («given» : Fin F.ins.length → Old) (i) :
    label D r «given» (.inl i) = .inl («given» i) := by
  unfold label
  rw [(lines D r).code_none (s:=.inl i) rfl]; rfl

theorem label_continues {Old : Type u} («given» : Fin F.ins.length → Old) {x y}
    (h : parent D r y = some x) : label D r «given» y = label D r «given» x := by
  unfold label; rw [(lines D r).code_some (show (lines D r).parent y = some x from h)]

theorem label_new {Old : Type u} («given» : Fin F.ins.length → Old) (v j)
    (h : r.prev v j = none) : label D r «given» (.inr ⟨v,j⟩) = .inr ⟨v,j⟩ := by
  unfold label
  rw [(lines D r).code_none (s:=.inr ⟨v,j⟩) (by simp [lines,parent,prevSink,h])]; rfl

theorem label_inj_origin {Old : Type u} {«given» : Fin F.ins.length → Old}
    (inj : ∀ {i j}, «given» i = «given» j → i=j) {x y} (h : label D r «given» x = label D r «given» y) :
    ((lines D r).code x).1 = ((lines D r).code y).1 := by
  unfold label at h
  cases e : ((lines D r).code x).1 <;> cases a : ((lines D r).code y).1 <;> simp [e,a] at h ⊢
  · exact inj h
  · exact h

theorem frontier_nodup {Old : Type u} {«given» : Fin F.ins.length → Old}
    (inj : ∀ {i j}, «given» i = «given» j → i=j) {n x y}
    (hx : F.born x ≤ n ∧ n < F.readAt (D.wire.toFun x))
    (hy : F.born y ≤ n ∧ n < F.readAt (D.wire.toFun y))
    (same : label D r «given» x = label D r «given» y) : x=y :=
  (lines D r).no_duplicate_at_cut (fun s => F.readAt (D.wire.toFun s))
    (fun e => Nat.le_of_eq (parent_cut D r e)) hx hy (label_inj_origin D r inj same)

/-- The recorded identity at a consuming port. -/
def takeLabel {Old : Type u} («given» : Fin F.ins.length → Old) (p : F.Snk) :=
  label D r «given» (D.wire.invFun p)

/-- The wire source is exactly the last preceding producer of the recorded
identity. This rule consults only labels, birth order, and the consumer rank,
not a stored adjacency table on the right of the equivalence. -/
theorem readback {Old : Type u} {«given» : Fin F.ins.length → Old}
    (inj : ∀ {i j}, «given» i = «given» j → i=j) (p : F.Snk) (x : F.Src) :
    x = D.wire.invFun p ↔
      label D r «given» x = takeLabel D r «given» p ∧ F.born x < F.readAt p ∧
      ∀ y, label D r «given» y = takeLabel D r «given» p → F.born y < F.readAt p → F.born y ≤ F.born x := by
  let s := D.wire.invFun p
  have bound : F.born s < F.readAt p := by simpa [s,D.wire.rightInv] using D.order s
  have latest : ∀ y, label D r «given» y = takeLabel D r «given» p → F.born y < F.readAt p → y=s ∨ (lines D r).Before y s := by
    intro y hy byt
    rcases (lines D r).same_origin (label_inj_origin D r inj hy) with e|e|e
    · exact .inl e
    · exact .inr e
    · have hstop : ∀ {a b}, (lines D r).Before a b → F.readAt (D.wire.toFun a) ≤ F.born b := by
        intro a b ab; induction ab with
        | first e => exact Nat.le_of_eq (parent_cut D r e)
        | later _ e ih => exact Nat.le_trans ih (Nat.le_of_lt ((lines D r).smaller e))
      have neq := hstop e
      rw [D.wire.rightInv] at neq; omega
  constructor
  · rintro rfl
    refine ⟨rfl,bound,?_⟩
    intro y e h
    rcases latest y e h with h'|h'
    · exact Nat.le_of_eq (congrArg F.born h')
    · exact Nat.le_of_lt ((lines D r).before_level h')
  · rintro ⟨e,h,all⟩
    rcases latest x e h with he|he
    · exact he
    · have hh := all s rfl bound; have hh' : F.born x < F.born s := (lines D r).before_level he
      omega

end Frame
end MST.Ports

