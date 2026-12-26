import MST.Transcript
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import MSTMath.Realizations
noncomputable section
namespace MST.Transcript
universe u
variable {S T : Type u}
theorem chronology_letters {r : Op S T → Op S T → Prop} (trans : ∀ {a b c}, r a b → r b c → r a c)
    {w : S → T} {l : List S} (one : ∀ s∈l, r (.inl s) (.inr (w s)))
    (two : l.Pairwise (fun a b => r (.inr (w a)) (.inl b))) :
    (letters (l.map (fun s => (s,w s)))).Pairwise r := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    have aa := one a (.head _)
    have one' : ∀ s∈l, r (.inl s) (.inr (w s)) := fun s hs => one s (.tail _ hs)
    obtain ⟨head,tail⟩ := List.pairwise_cons.1 two
    have aft : ∀ y ∈ letters (l.map (fun s => (s,w s))), r (.inr (w a)) y := by
      intro y hy
      cases y with
      | inl s =>
        obtain ⟨_,hp⟩ := (left_mem ..).1 hy
        obtain ⟨x,hx,eq⟩ := List.mem_map.1 hp
        have he : x=s := congrArg Prod.fst eq
        exact he ▸ head _ hx
      | inr t =>
        obtain ⟨_,hp⟩ := (right_mem ..).1 hy
        obtain ⟨x,hx,eq⟩ := List.mem_map.1 hp
        have he : w x=t := congrArg Prod.snd eq
        exact he ▸ trans (head _ hx) (one' _ hx)
    apply List.pairwise_cons.2
    refine ⟨?_,List.pairwise_cons.2 ⟨aft,ih one' tail⟩⟩
    intro y hy
    rcases List.mem_cons.1 hy with e|e
    · exact e ▸ aa
    · exact trans aa (aft y e)
end MST.Transcript

namespace MST.Ports.Frame
open MST.IdentityChains
universe u v
variable {A R T : Type u} [LinearOrder T] {F : Frame A R T} (D : F.Graph (· ≤ ·)) (r : F.Retention)

theorem parent_equal_time {s t} (h : parent D r s = some t) :
    F.snkTime (D.wire.toFun t) = F.srcTime s := by
  obtain ⟨v,j,i,hs,ht,_⟩ := prev_exact r (parent_exact D r h)
  rw [hs,ht]; rfl

theorem before_separates {s t} (h : (lines D r).Before s t) :
    F.readAt (D.wire.toFun s) ≤ F.born t ∧ F.snkTime (D.wire.toFun s) ≤ F.srcTime t := by
  induction h with
  | first e => exact ⟨(parent_cut D r e).le,(parent_equal_time D r e).le⟩
  | later _ e ih =>
    exact ⟨ih.1.trans (Nat.le_of_lt ((lines D r).smaller e)),ih.2.trans ((D.timed _).trans (parent_equal_time D r e).le)⟩

namespace Run
variable {N : Type u} {D r} (a : Run D r N)
theorem roots_of_equal {s t} (e : a.name s=a.name t) : ((lines D r).code s).1 = ((lines D r).code t).1 := by
  have he : a.name (origin D r s).val = a.name (origin D r t).val :=
    (a.at_origin s).symm.trans (e.trans (a.at_origin t))
  exact congrArg Subtype.val (a.distinctBirths he)

include a in
def entries (n : N) : List F.Src := by
  classical
  let free := Fintype.equivFin F.Src
  let key := fun (s : F.Src) => toLex (F.born s,free s)
  letI : LinearOrder F.Src := LinearOrder.lift' key (by
    intro x y h; apply free.injective; exact congrArg (fun k => (ofLex k).2) h)
  exact (Finset.univ.filter (fun s => a.name s=n)).sort (· ≤ ·)

@[simp] theorem entries_mem (n) (s) : s ∈ a.entries n ↔ a.name s=n := by
  classical
  unfold entries; simp

theorem entries_nodup (n) : (a.entries n).Nodup := by
  classical
  unfold entries; apply Finset.sort_nodup

theorem entries_before (n) : (a.entries n).Pairwise ((lines D r).Before) := by
  classical
  let free := Fintype.equivFin F.Src
  let key := fun (s : F.Src) => toLex (F.born s,free s)
  letI : LinearOrder F.Src := LinearOrder.lift' key (by
    intro x y h; apply free.injective; exact congrArg (fun k => (ofLex k).2) h)
  let l := a.entries n
  have hsort : l.Pairwise (· ≤ ·) := Finset.pairwise_sort ..
  have hg : l.Pairwise (fun x y => a.name x = n ∧ a.name y = n) := by
    apply (List.pairwise_iff_getElem).2
    intro i j hi hj _
    exact ⟨(a.entries_mem ..).1 (List.getElem_mem ..),(a.entries_mem ..).1 (List.getElem_mem ..)⟩
  apply (List.pairwise_iff_getElem).2
  intro i j hi hj hij
  have names := (List.pairwise_iff_getElem.1 hg) i j hi hj hij
  have he := a.roots_of_equal (names.1.trans names.2.symm)
  have ne : l[i] ≠ l[j] := (List.pairwise_iff_getElem.1 (a.entries_nodup n)) i j hi hj hij
  have lorder := (List.pairwise_iff_getElem.1 hsort) i j hi hj hij
  change key (l[i]) ≤ key (l[j]) at lorder
  have lr : F.born l[i] ≤ F.born l[j] := by
    rcases Prod.Lex.toLex_le_toLex.1 lorder with lt|⟨eq,_⟩; exact lt.le; exact eq.le
  rcases (lines D r).same_origin he with e|e|e
  · exact (ne e).elim
  · exact e
  · exact (Nat.not_lt_of_ge lr ((lines D r).before_level e)).elim

/-- The chronological tapes are constructed on the already-used names.
The supplied typing below permits unused names as well. -/
def journal (species : N → A) (typed : ∀ s, species (a.name s)=F.srcSort s) :
    CheckedLog F N (· ≤ ·) where
  toLog := Transcript.encode D.wire a.name a.entries a.entries_mem a.entries_nodup
  types := species
  src_type := typed
  snk_type t := by
    change species (a.name (D.wire.invFun t)) = F.snkSort t
    rw [typed,D.species,D.wire.rightInv]
  phases n := by
    apply Transcript.chronology_letters (r:=fun x y => F.phase x < F.phase y) (w:=D.wire.toFun) (l:=a.entries n) Nat.lt_trans (fun s _ => ?_)
    · apply (a.entries_before n).imp
      intro x y e; have h := (before_separates D r e).1
      change 2*F.readAt (D.wire.toFun x) < 2*F.born y+1; omega
    · have h := D.order s
      change 2*F.born s+1 < 2*F.readAt (D.wire.toFun s); omega
  clock n := by
    apply Transcript.chronology_letters (r:=fun x y => F.stamp x ≤ F.stamp y) (w:=D.wire.toFun) (l:=a.entries n) (fun x y => le_trans x y) (fun s _ => D.timed s)
    exact (a.entries_before n).imp (fun e => (before_separates D r e).2)

theorem T3_graph_roundtrip (species : N → A) (typed : ∀ s, species (a.name s)=F.srcSort s) :
    (a.journal species typed).decode = D := by
  symm
  apply CheckedLog.decode_unique
  exact Transcript.encode_matched D.wire a.name a.entries a.entries_mem a.entries_nodup

end Run
/-- Independent operational checks: retained outputs read the same local name;
every other issuance (including the input boundary) must be the first occurrence
on its name tape. No graph and no global injectivity postulate occur here. -/
structure LocalRules (F : Frame A R T) (r : F.Retention) {N : Type u} (L : CheckedLog F N (· ≤ ·)) : Prop where
  retained : ∀ {s t}, prevSink r s = some t → L.emit s = L.take t
  fresh : ∀ s, prevSink r s = none → (L.tape (L.emit s)).head? = some (.inl s)

namespace CheckedLog
variable {N : Type u} (L : CheckedLog F N (· ≤ ·)) (r : F.Retention)
def replay (h : LocalRules F r L) : Run L.decode r N where
  name := L.emit
  carry {s t} p := by
    have e := h.retained (parent_exact L.decode r p)
    exact e.trans (L.toLog.agree (L.toLog.find_right t).choose_spec)
  distinctBirths := by
    intro s t same
    have unpaired (x : Origins L.decode r) : prevSink r x.val = none := by
      have hx := x.property
      change (prevSink r x.val).map L.decode.wire.invFun = none at hx
      cases e : prevSink r x.val with
      | none => rfl
      | some p => simp [e] at hx
    have hs := h.fresh _ (unpaired s)
    have ht := h.fresh _ (unpaired t)
    change L.emit s.val = L.emit t.val at same
    rw [same] at hs
    exact Subtype.ext (Sum.inl.inj (Option.some.inj (hs.symm.trans ht)))
end CheckedLog

namespace Run
variable {N : Type u} {D r} (a : Run D r N)
theorem journal_valid (species : N → A) (typed : ∀ s, species (a.name s)=F.srcSort s) :
    LocalRules F r (a.journal species typed) := by
  constructor
  · intro s t e
    change a.name s = a.name (D.wire.invFun t)
    apply a.carry
    simp [parent,e]
  · intro s e
    have hs : s ∈ a.entries (a.name s) := (a.entries_mem ..).2 rfl
    have step := a.entries_before (a.name s)
    change (Transcript.letters ((a.entries (a.name s)).map (fun x => (x,D.wire.toFun x)))).head? = _
    cases eq : a.entries (a.name s) with
    | nil => rw [eq] at hs; contradiction
    | cons x xs =>
      rw [eq] at hs step
      rcases List.mem_cons.1 hs with same|tail
      · cases same; rfl
      · have bad := (List.pairwise_cons.1 step).1 _ tail
        have hx : (lines D r).parent s = none := by simp [lines,parent,e]
        cases bad with
        | first h => rw [hx] at h; contradiction
        | later _ h => rw [hx] at h; contradiction

/-- The reconstructed execution reproduces every actual name on the input
and output registers. The same clock and finite
ports, including the boundaries, are preserved. -/
theorem journal_replay_name (species : N → A) (typed : ∀ s, species (a.name s)=F.srcSort s) :
    ((a.journal species typed).replay r (a.journal_valid species typed)).name = a.name := rfl
end Run

/-- Any correctly typed distinct input assignment obtains a finite extension
by actual output ports, a raw transcript with the required birth and retention
checks, and exact recovery of the original physical graph. -/
theorem T3_realize {Old : Type u} («given» : Fin F.ins.length → Old) (inj : Function.Injective «given»)
    (species : Old → A) (correct : ∀ i, species («given» i) = F.srcSort (.inl i)) :
    ∃ L : CheckedLog F (Old ⊕ ((v:F.E) × F.Output v)) (· ≤ ·),
      LocalRules F r L ∧ L.decode = D ∧ ∀ i, L.emit (.inl i) = .inl («given» i) := by
  let names := actual D r inj
  let ty : (Old ⊕ ((v:F.E) × F.Output v)) → A := Sum.elim species (fun p => F.srcSort (.inr p))
  have ok (s) : ty (names.name s) = F.srcSort s := by
    change ty ((((lines D r).code s).1).map «given» id) = F.srcSort s
    rw [origin_sort D r s]
    cases eq : ((lines D r).code s).1 with
    | inl i => exact correct i
    | inr t => rfl
  exact ⟨names.journal ty ok,names.journal_valid ty ok,names.T3_graph_roundtrip ty ok,label_input D r «given»⟩
namespace CheckedLog
variable {N : Type u} (L : CheckedLog F N (· ≤ ·)) (r : F.Retention)
theorem replay_typed (h : LocalRules F r L) (s) :
    L.types ((L.replay r h).name s) = F.srcSort s := L.src_type s

/-- The converse roundtrip starts from independently recorded names and
operations. Even the full ordered per-name observation tapes are reproduced,
not just their lengths or membership sets. -/
theorem T3_log_roundtrip (h : LocalRules F r L) (n : N) :
    ((L.replay r h).journal L.types (L.replay_typed r h)).tape n = L.tape n := by
  let J := (L.replay r h).journal L.types (L.replay_typed r h)
  have consumed (t) : J.take t = L.take t := by
    change L.emit (L.decode.wire.invFun t) = L.take t
    have hh := L.toLog.agree (L.toLog.find_left t).choose_spec
    exact hh.symm
  have same (x : Transcript.Op F.Src F.Snk) : x ∈ J.tape n ↔ x ∈ L.tape n := by
    cases x with
    | inl s => rw [J.source_iff,L.source_iff]; rfl
    | inr t => rw [J.sink_iff,L.sink_iff,consumed]
  have perm := (List.perm_ext_iff_of_nodup (J.once n) (L.once n)).2 same
  apply perm.eq_of_pairwise (le:=fun x y => F.phase x < F.phase y) _ (J.phases n) (L.phases n)
  intro x _ y _ xy yx
  exact (Nat.lt_asymm xy yx).elim
end CheckedLog
end MST.Ports.Frame
