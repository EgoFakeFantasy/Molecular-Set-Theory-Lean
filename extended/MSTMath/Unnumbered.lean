import MSTMath.WireLaws
import Mathlib.Data.Fintype.Sum
noncomputable section
namespace MST.Ports
universe u
/-- Unnumbered abstract finite interfaces. The node type does not carry an order. -/
structure Interfaces (A R T : Type u) (E : Type) where
  sig : Signature A R
  tags : E → R × T
  ins : List (A × T)
  outs : List (A × T)
namespace Interfaces
variable {A R T : Type u} {E : Type} (S : Interfaces A R T E)
abbrev Slots (ar : R → List A) := (e:E) × Fin (ar (S.tags e).1).length
abbrev Src := Fin S.ins.length ⊕ S.Slots S.sig.outputs
abbrev Snk := Fin S.outs.length ⊕ S.Slots S.sig.inputs
def label (word : List (A × T)) (ar : R → List A) : Fin word.length ⊕ S.Slots ar → A × T :=
  Sum.elim word.get (fun ⟨e,i⟩ => ((ar (S.tags e).1)[i],(S.tags e).2))
def Link (w : S.Src ≃ S.Snk) (v z : E) := ∃ i j, w (.inr ⟨v,i⟩) = .inr ⟨z,j⟩
structure Net (le : T → T → Prop) where
  wire : S.Src ≃ S.Snk
  species : ∀ x, (S.label S.ins S.sig.outputs x).1 = (S.label S.outs S.sig.inputs (wire x)).1
  clock : ∀ x, le (S.label S.ins S.sig.outputs x).2 (S.label S.outs S.sig.inputs (wire x)).2
  acyclic : ∀ v, ¬Relation.TransGen (S.Link wire) v v
def frame {n} (v : Fin n ≃ E) : Frame A R T where
  sig := S.sig
  events := n
  tag i := (S.tags (v i)).1
  atTime i := (S.tags (v i)).2
  ins := S.ins
  outs := S.outs
def transfer {n} (v : Fin n ≃ E) (word : List (A × T)) (ar : R → List A) :
    (Fin word.length ⊕ ((i : Fin n) × Fin (ar (S.tags (v i)).1).length)) ≃
    (Fin word.length ⊕ S.Slots ar) := (Equiv.refl _).sumCongr (Equiv.sigmaCongrLeft (β:=fun e => Fin (ar (S.tags e).1).length) v)
abbrev srcBack {n} (v : Fin n ≃ E) : (S.frame v).Src ≃ S.Src := S.transfer v S.ins S.sig.outputs
abbrev snkBack {n} (v : Fin n ≃ E) : (S.frame v).Snk ≃ S.Snk := S.transfer v S.outs S.sig.inputs
theorem label_src {n} (v : Fin n ≃ E) (s : (S.frame v).Src) :
    S.label S.ins S.sig.outputs (S.srcBack v s) = ((S.frame v).srcSort s,(S.frame v).srcTime s) := by
  cases s <;> rfl
theorem label_snk {n} (v : Fin n ≃ E) (t : (S.frame v).Snk) :
    S.label S.outs S.sig.inputs (S.snkBack v t) = ((S.frame v).snkSort t,(S.frame v).snkTime t) := by
  cases t <;> rfl
structure NativeRetention where
  prev : (e:E) → Fin (S.sig.outputs (S.tags e).1).length → Option (Fin (S.sig.inputs (S.tags e).1).length)
  inj : ∀ {e i j k}, prev e i = some k → prev e j = some k → i=j
  typed : ∀ {e i k}, prev e i = some k → (S.sig.outputs (S.tags e).1)[i]=(S.sig.inputs (S.tags e).1)[k]
def retention {n} (v : Fin n ≃ E) (r : S.NativeRetention) : (S.frame v).Retention where
  prev i := r.prev (v i)
  inj := fun h k => r.inj h k
  sameSort := fun h => r.typed h
namespace Net
variable {S} {le : T → T → Prop} (N : S.Net le)
def transportWire {n} (v : Fin n ≃ E) := ((S.srcBack v).trans N.wire).trans (S.snkBack v).symm
theorem wire_returns {n} (v : Fin n ≃ E) (s : (S.frame v).Src) :
    S.snkBack v (N.transportWire v s) = N.wire (S.srcBack v s) := by simp [transportWire]
/-- Order is a consequence of acyclicity plus the chosen topological numbering;
it is not a precondition on the original event names. -/
def numbered {n} (v : Fin n ≃ E)
    (ord : ∀ {x y}, S.Link N.wire (v x) (v y) → x<y) : (S.frame v).Graph le where
  wire := let f := N.transportWire v; ⟨f,f.symm,f.left_inv,f.right_inv⟩
  species s := by
    have h := N.species (S.srcBack v s)
    rw [←N.wire_returns v s,S.label_src,S.label_snk] at h; exact h
  timed s := by
    have h := N.clock (S.srcBack v s)
    rw [←N.wire_returns v s,S.label_src,S.label_snk] at h; exact h
  order s := by
    change (S.frame v).born s < (S.frame v).readAt (N.transportWire v s)
    have h := N.wire_returns v s
    rcases he : N.transportWire v s with j|⟨j,p⟩ <;> rw [he] at h
    · rcases s with i|⟨i,k⟩
      · exact Nat.zero_lt_succ _
      · exact Nat.succ_lt_succ i.isLt
    · rcases s with i|⟨i,k⟩
      · exact Nat.zero_lt_succ _
      · exact Nat.succ_lt_succ (ord ⟨k,p,h.symm⟩)
theorem exists_numbered [Fintype E] :
    ∃ (v : Fin (Fintype.card E) ≃ E) (G : (S.frame v).Graph le),
      ∀ s, S.snkBack v (G.wire.toFun s) = N.wire (S.srcBack v s) := by
  obtain ⟨f,h⟩ := number_DAG _ N.acyclic
  have ord {x y} (e : S.Link N.wire (f.symm x) (f.symm y)) : x<y := by simpa using h e
  exact ⟨f.symm,N.numbered f.symm ord,N.wire_returns f.symm⟩
/-- Every finite, unnumbered, acyclic port network has a journal. Decoding
the journal, then transporting the labels back, recovers every original
wire at its original boundary and port numbers. -/
theorem realize_unnumbered [Fintype E] [LinearOrder T] (G : S.Net (·≤·))
    (r : S.NativeRetention) {Old : Type u} («given» : Fin S.ins.length → Old) (one : Function.Injective «given»)
    (species : Old → A) (typed : ∀ i, species («given» i) = (S.ins.get i).1) :
    ∃ (v : Fin (Fintype.card E) ≃ E)
      (L : Frame.CheckedLog (S.frame v) (Old ⊕ ((e:(S.frame v).E) × (S.frame v).Output e)) (·≤·)),
      Frame.LocalRules (S.frame v) (S.retention v r) L ∧
      (∀ i, L.emit (.inl i) = .inl («given» i)) ∧
      ∀ s, S.snkBack v (L.decode.wire.toFun s) = G.wire (S.srcBack v s) := by
  obtain ⟨v,D,recovers⟩ := G.exists_numbered
  obtain ⟨L,loc,eq,h⟩ := Frame.T3_realize D (S.retention v r) «given» one species typed
  exact ⟨v,L,loc,h,eq ▸ recovers⟩
end Net
end Interfaces

end MST.Ports
namespace MST.Wires
open MST.Diagrams MST.Ports
variable {A R T : Type u} {sig : Signature A R} {le : T → T → Prop}
local notation "D" => Term sig le
def ports {a b} (p : D a b) : Interfaces A R T (Occ p) :=
  ⟨sig,tag p,a,b⟩
@[instance_reducible] def finiteOcc {a b} (p : D a b) : Fintype (Occ p) := match p with
  | .id .. | .wait .. | .exchange .. => inferInstanceAs (Fintype PEmpty)
  | .event .. => inferInstanceAs (Fintype PUnit)
  | .seq x y | .par x y => letI := finiteOcc x; letI := finiteOcc y; inferInstanceAs (Fintype (Occ x ⊕ Occ y))
/-- Denotation now has the actual graph laws, not merely a port count. No
rank parameter or causal ordering is needed from the author of a term. -/
def denotation (lr : ∀ t, le t t) (lt : ∀ {t u v}, le t u → le u v → le t v)
    {a b} (p : D a b) : (ports p).Net le where
  wire := interpret p
  species s := by
    have H := well_wired lr lt p 0 (depth p) (by omega) s
    rcases h : interpret p s with x|x <;> rw [h] at H <;> cases s <;> exact H.1
  clock s := by
    have H := well_wired lr lt p 0 (depth p) (by omega) s
    rcases h : interpret p s with x|x <;> rw [h] at H <;> cases s <;> exact H.2.1
  acyclic e h := by
    have one {i j} (edge : (ports p).Link (interpret p) i j) : rank p 0 i < rank p 0 j := by
      obtain ⟨k,y,edge⟩ := edge
      have H := well_wired lr lt p 0 (depth p) (by omega) (.inr ⟨i,k⟩)
      change interpret p (.inr (⟨i,k⟩ : Slots sig.outputs p)) = .inr (⟨j,y⟩ : Slots sig.inputs p) at edge
      rw [edge] at H; exact H.2.2
    have path {i j} (w : Relation.TransGen ((ports p).Link (interpret p)) i j) : rank p 0 i < rank p 0 j := by
      induction w with
      | single e => exact one e
      | tail z e ih => exact Nat.lt_trans ih (one e)
    exact Nat.lt_irrefl _ (path h)

end MST.Wires
