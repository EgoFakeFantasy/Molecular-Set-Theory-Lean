import MST.Ports
namespace MST.Transcript
universe u v
variable {S T : Type u}
abbrev Op (S T : Type u) := S ⊕ T

/-- A one-name log contains alternating issue and consume records. The finite
parser rejects reading an absent name, overwriting a live name, or leaving an
unreported final name. No wire identifiers or adjacency table are input. -/
def parse : List (Op S T) → Option (List (S × T))
  | [] => some []
  | .inl s :: .inr t :: tail => (parse tail).map ((s,t) :: ·)
  | _ => none

def letters : List (S × T) → List (Op S T)
  | [] => []
  | (s,t) :: tail => .inl s :: .inr t :: letters tail

@[simp] theorem parse_letters (ps : List (S × T)) : parse (letters ps) = some ps := by
  induction ps with
  | nil => rfl
  | cons p _ ih => cases p; simp [letters,parse,ih]

theorem exact_parse {l : List (Op S T)} {ps : List (S × T)} (h : parse l = some ps) :
    l = letters ps := by
  cases l with
  | nil => have hp : [] = ps := Option.some.inj h; subst ps; rfl
  | cons a rest =>
    cases a with
    | inr t => simp [parse] at h
    | inl s =>
      cases rest with
      | nil => simp [parse] at h
      | cons b tail =>
        cases b with
        | inl s' => simp [parse] at h
        | inr t =>
          cases hp : parse tail with
          | none => simp [parse,hp] at h
          | some more =>
            have hm : (s,t)::more = ps := by simpa [parse,hp] using h
            subst ps; simp [letters,←exact_parse hp]
termination_by l.length

theorem left_mem (s : S) (ps : List (S × T)) :
    Sum.inl s ∈ letters ps ↔ ∃ t, (s,t) ∈ ps := by
  induction ps with
  | nil => simp [letters]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp [letters,ih,exists_or]

theorem right_mem (t : T) (ps : List (S × T)) :
    Sum.inr t ∈ letters ps ↔ ∃ s, (s,t) ∈ ps := by
  induction ps with
  | nil => simp [letters]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp [letters,ih,exists_or]

theorem unique_pair {ps : List (S × T)} (nd : (letters ps).Nodup)
    {s t} (hst : (s,t)∈ps) :
    (∀ {t'}, (s,t')∈ps → t=t') ∧ (∀ {s'}, (s',t)∈ps → s=s') := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have h := List.nodup_cons.1 nd
    obtain ⟨nlt,nt⟩ := List.nodup_cons.1 h.2
    have nl : ¬ ∃ d, (a,d) ∈ ps := fun v => h.1 (.tail _ ((left_mem ..).2 v))
    have nr : ¬ ∃ c, (c,b) ∈ ps := fun v => nlt ((right_mem ..).2 v)
    rcases List.mem_cons.1 hst with e|e
    · cases e
      constructor
      · intro d hd; rcases List.mem_cons.1 hd with hp|hp
        · exact (congrArg Prod.snd hp).symm
        · exact (nl ⟨_,hp⟩).elim
      · intro c hc; rcases List.mem_cons.1 hc with hp|hp
        · exact (congrArg Prod.fst hp).symm
        · exact (nr ⟨_,hp⟩).elim
    · obtain ⟨il,ir⟩ := ih nt e
      constructor
      · intro d hd; rcases List.mem_cons.1 hd with hp|hp
        · cases hp; exact (nl ⟨_,e⟩).elim
        · exact il hp
      · intro c hc; rcases List.mem_cons.1 hc with hp|hp
        · cases hp; exact (nr ⟨_,e⟩).elim
        · exact ir hp

/-- Names index the separate chronological views of the independently
recorded port log. The two coverage clauses check completeness directly on
the raw records, not on the parser's resulting source--sink pairs. -/
structure Log (S T : Type u) (N : Type v) where
  emit : S → N
  take : T → N
  tape : N → List (Op S T)
  source_iff : ∀ n s, .inl s ∈ tape n ↔ emit s = n
  sink_iff : ∀ n t, .inr t ∈ tape n ↔ take t = n
  once : ∀ n, (tape n).Nodup
  accepted : ∀ n, (parse (tape n)).isSome

namespace Log
variable {N : Type v} (L : Log S T N)
def pairs (n : N) := (parse (L.tape n)).get (L.accepted n)
theorem read_all (n : N) : L.tape n = letters (L.pairs n) := exact_parse (Option.some_get _).symm
def Matched (s : S) (t : T) := (s,t) ∈ L.pairs (L.emit s)

theorem agree {s t} (h : L.Matched s t) : L.take t = L.emit s := by
  apply (L.sink_iff ..).1
  rw [L.read_all]; exact (right_mem ..).2 ⟨s,h⟩

theorem find_right (s : S) : ∃ t, L.Matched s t := by
  have hs := (L.source_iff (L.emit s) s).2 rfl
  rw [L.read_all] at hs; exact (left_mem ..).1 hs

theorem find_left (t : T) : ∃ s, L.Matched s t := by
  have ht := (L.sink_iff (L.take t) t).2 rfl
  rw [L.read_all] at ht
  obtain ⟨s,hs⟩ := (right_mem ..).1 ht
  have hh : L.emit s = L.take t := by
    apply (L.source_iff ..).1; rw [L.read_all]; exact (left_mem ..).2 ⟨_,hs⟩
  exact ⟨s,by simpa [Matched,hh] using hs⟩

theorem faithful {s t s' t'} (a : L.Matched s t) (b : L.Matched s' t') :
    (s=s' → t=t') ∧ (t=t' → s=s') := by
  have nd (n) : (letters (L.pairs n)).Nodup := L.read_all n ▸ L.once n
  constructor
  · rintro rfl; exact (unique_pair (nd _) a).1 b
  · rintro rfl
    have e := (L.agree a).symm.trans (L.agree b)
    exact (unique_pair (nd _) a).2 (e.symm ▸ b : (s',t)∈L.pairs (L.emit s))

noncomputable def wiring : MST.Iso S T where
  toFun s := (L.find_right s).choose
  invFun t := (L.find_left t).choose
  leftInv s := (L.faithful (L.find_left _).choose_spec (L.find_right s).choose_spec).2 rfl
  rightInv t := (L.faithful (L.find_right _).choose_spec (L.find_left t).choose_spec).1 rfl

theorem wiring_spec (s : S) (t : T) : L.wiring.toFun s = t ↔ L.Matched s t := by
  constructor
  · rintro rfl; exact (L.find_right s).choose_spec
  · intro h; exact (L.faithful (L.find_right s).choose_spec h).1 rfl

/-- Every accepted record is reconstructed from its raw tapes by one unique
bijection; no matching or equivalence was requested as input. -/
theorem unique_wiring (w : MST.Iso S T) (fits : ∀ s, L.Matched s (w.toFun s)) :
    w.toFun = L.wiring.toFun := funext fun s => ((L.wiring_spec ..).2 (fits s)).symm
end Log
end MST.Transcript
namespace MST.Transcript
universe u v
variable {S T : Type u} {N : Type v}

/-- A pair actually recovered by the parser occurs in the specified
order in every pairwise-ordered raw tape. -/
theorem observed {rel : Op S T → Op S T → Prop} {ps : List (S × T)}
    (ok : (letters ps).Pairwise rel) {s t} (h : (s,t)∈ps) : rel (.inl s) (.inr t) := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    rcases List.mem_cons.1 h with he|he
    · cases he; exact (List.pairwise_cons.1 ok).1 _ (.head _)
    · exact ih (List.pairwise_cons.1 (List.pairwise_cons.1 ok).2).2 he

/-- No raw port can be repeated when enumerating the original sources once
and recording each consumer according to an actual bijective wiring. -/
theorem encode_once (w : MST.Iso S T) {l : List S} (nd : l.Nodup) :
    (letters (l.map (fun s => (s,w.toFun s)))).Nodup := by
  induction l with
  | nil => exact .nil
  | cons s l ih =>
    obtain ⟨nl,nt⟩ := List.nodup_cons.1 nd
    simp only [List.map_cons,letters,List.nodup_cons,List.mem_cons,Sum.inl_ne_inr,false_or]
    refine ⟨?_,?_,ih nt⟩
    · rw [left_mem]
      rintro ⟨t,ht⟩; obtain ⟨x,ha,eq⟩ := List.mem_map.1 ht
      have he : x = s := congrArg Prod.fst eq
      exact nl (he ▸ ha)
    · rw [right_mem]
      rintro ⟨a,ha⟩; obtain ⟨x,hx,eq⟩ := List.mem_map.1 ha
      have he : x=s := by simpa [w.leftInv] using congrArg w.invFun (congrArg Prod.snd eq)
      exact nl (he ▸ hx)

def encode (w : MST.Iso S T) (name : S → N) (ls : N → List S)
    (mem : ∀ n s, s ∈ ls n ↔ name s = n) (once : ∀ n, (ls n).Nodup) : Log S T N where
  emit := name
  take := fun t => name (w.invFun t)
  tape n := letters ((ls n).map (fun s => (s,w.toFun s)))
  once n := encode_once w (once n)
  accepted n := by simp
  source_iff n s := by
    rw [left_mem,←mem]
    constructor
    · rintro ⟨t,ht⟩; obtain ⟨x,hs,eq⟩ := List.mem_map.1 ht
      have he : x = s := congrArg Prod.fst eq
      exact he ▸ hs
    · intro hs; exact ⟨_,List.mem_map.2 ⟨_,hs,rfl⟩⟩
  sink_iff n t := by
    rw [right_mem,←mem]
    constructor
    · rintro ⟨s,hs⟩; obtain ⟨x,hx,eq⟩ := List.mem_map.1 hs
      have he : x=w.invFun t := by simpa [w.leftInv] using congrArg w.invFun (congrArg Prod.snd eq)
      exact he ▸ hx
    · intro ht; exact ⟨w.invFun t, List.mem_map.2 ⟨_,ht,Prod.ext rfl (w.rightInv _)⟩⟩

theorem encode_matched (w : MST.Iso S T) (name : S → N) (ls : N → List S)
    (mem : ∀ n s, s ∈ ls n ↔ name s = n) (once : ∀ n, (ls n).Nodup) (s : S) :
    (encode w name ls mem once).Matched s (w.toFun s) := by
  let L := encode w name ls mem once
  have p n : L.pairs n = (ls n).map (fun x => (x,w.toFun x)) := by
    have a := Option.some_get (L.accepted n)
    change some (L.pairs n) = parse (letters _) at a
    exact Option.some.inj (a.trans (parse_letters _))
  change (s,w.toFun s) ∈ L.pairs (name s)
  rw [p]; exact List.mem_map.2 ⟨s,(mem ..).2 rfl,rfl⟩

theorem decode_encode (w : MST.Iso S T) (name : S → N) (ls : N → List S)
    (mem : ∀ n s, s ∈ ls n ↔ name s = n) (once : ∀ n, (ls n).Nodup) :
    (encode w name ls mem once).wiring.toFun = w.toFun :=
  ((encode ..).unique_wiring w (encode_matched w name ls mem once)).symm

end MST.Transcript

namespace MST.Ports.Frame
universe u
variable {A R T N : Type u} {F : MST.Ports.Frame A R T} {le : T → T → Prop}
def phase (F : MST.Ports.Frame A R T) : Transcript.Op F.Src F.Snk → Nat
  | .inl s => 2*F.born s+1
  | .inr t => 2*F.readAt t

def stamp (F : MST.Ports.Frame A R T) : Transcript.Op F.Src F.Snk → T
  | .inl s => F.srcTime s
  | .inr t => F.snkTime t

/-- Semantic checks on a record without wiring. Chronological comparisons
are on the whole name-tape, not on already paired ports. -/
structure CheckedLog (F : MST.Ports.Frame A R T) (N : Type u) (le : T → T → Prop)
    extends Transcript.Log F.Src F.Snk N where
  types : N → A
  src_type : ∀ s, types (emit s) = F.srcSort s
  snk_type : ∀ t, types (take t) = F.snkSort t
  phases : ∀ n, (tape n).Pairwise fun x y => F.phase x < F.phase y
  clock : ∀ n, (tape n).Pairwise fun x y => le (F.stamp x) (F.stamp y)

namespace CheckedLog
variable (L : CheckedLog F N le)
noncomputable def decode : F.Graph le where
  wire := L.toLog.wiring
  species s := by
    have e := L.toLog.agree (L.toLog.find_right s).choose_spec
    exact (L.src_type s).symm.trans ((congrArg L.types e.symm).trans (L.snk_type _))
  timed s := by
    apply Transcript.observed (rel:=fun x y => le (F.stamp x) (F.stamp y)) _ (L.toLog.find_right s).choose_spec
    simpa only [←L.toLog.read_all] using L.clock (L.emit s)
  order s := by
    have h := L.phases (L.emit s)
    change (L.toLog.tape (L.emit s)).Pairwise _ at h
    rw [L.toLog.read_all] at h
    have hh := Transcript.observed h (L.toLog.find_right s).choose_spec
    change 2*F.born s+1 < 2*F.readAt (L.toLog.wiring.toFun s) at hh
    omega

theorem decode_unique (D : F.Graph le)
    (h : ∀ s, L.toLog.Matched s (D.wire.toFun s)) : D = L.decode := by
  cases D with
  | mk w hs ht ho =>
    have fe := L.toLog.unique_wiring w h
    have wi : w = L.toLog.wiring := by
      cases w with
      | mk f g li ri =>
        dsimp at fe
        have ge : g=L.toLog.wiring.invFun := by
          funext t
          calc g t = g (L.toLog.wiring.toFun (L.toLog.wiring.invFun t)) := congrArg g (L.toLog.wiring.rightInv t).symm
               _ = L.toLog.wiring.invFun t := by rw [←fe]; exact li _
        cases e : L.toLog.wiring with
        | mk f' g' l' r' => rw [e] at fe ge; simp at fe ge; cases fe; cases ge; rfl
    cases wi; rfl
end CheckedLog
end MST.Ports.Frame
