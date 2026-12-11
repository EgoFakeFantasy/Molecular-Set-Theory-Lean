import MST.DirectWait
import MSTMath.TraceSemantics
noncomputable section
namespace MST.Diagrams.Free
universe u v
set_option autoImplicit false
variable {A R T : Type u} {S : Ports.Signature A R} {le : T → T → Prop}
variable {lr : ∀ t,le t t} {lt : ∀ {s t u},le s t→le t u→le s u}
local notation "B" => Box S lr lt
local notation "H" => Hom S lr lt
local notation "O" => ops S lr lt
local notation "L" => laws S lr lt
local notation "𝟙" => Box.one (S:=S) (lr:=lr) (lt:=lt)
local notation "χ" => Box.swap (S:=S) (lr:=lr) (lt:=lt)
local infixr:55 " ≫ " => Box.seq
local infixr:65 " ⊗ " => Box.par

open Route
variable {X : Type v} {d:X → A × T}
variable {x y z r t : List X} {f g k i j : Box S lr lt}
variable {m n : Mark R T X} {v w : Bag R T X}

local notation "E" => Box.atom (S:=S) (lr:=lr) (lt:=lt)
local notation "W" => Box.pause (S:=S) (lr:=lr) (lt:=lt)

/-- Each physical token keeps its own source object. Waiting happens just
before use, independently of any chronology chosen for unrelated events. -/
structure Gate (d:X → A × T) (m:Mark R T X) (f:B) : Prop where
  outType : m.outs.map d = atDate m.clock (S.outputs m.tag)
  form : ∃ i, Box.Delay (m.ins.map d) (atDate m.clock (S.inputs m.tag)) i ∧
    f=(i ≫ E m.tag m.clock)
theorem Gate.ends (h:Gate d m f) : f.src=m.ins.map d ∧ f.dst=m.outs.map d := by
  obtain ⟨o,i,hi,rfl⟩ := h
  have u : i.dst=(E m.tag m.clock).src := hi.ends.2
  rw [Box.src_seq u,Box.dst_seq u]; exact ⟨hi.ends.1,o.symm⟩
theorem Gate.unique (h:Gate d m f) (k:Gate d m g) : f=g := by
  obtain ⟨_,i,hi,rfl⟩ := h; obtain ⟨_,j,hj,rfl⟩ := k
  rw [hi.unique hj]

/-- One arbitrary sequentialization, with the actual routing arrow and
ordered spectator list at each step. The event index is a multiset: no
schedule or chosen common normal form is encoded in the index. -/
inductive Schedule (d:X → A × T) : List X → List X → Bag R T X → B → Prop where
  | done {x y:List X} {f:B} : Routes d x y f → Schedule d x y 0 f
  | next {x r y:List X} {m:Mark R T X} {f i k:B} {v:Bag R T X} :
      Routes d x (m.ins++r) f → Gate d m i → Schedule d (m.outs++r) y v k →
      Schedule d x y (m ::ₘ v) (f ≫ (i ⊗ 𝟙 (r.map d)) ≫ k)
namespace Schedule
theorem links (u:Routes d x (m.ins++r) f) (p:Gate d m i) (h:k.src=(m.outs++r).map d) :
    f.dst=(i ⊗ 𝟙 (r.map d)).src ∧ (i ⊗ 𝟙 (r.map d)).dst=k.src := by
  simp [u.ends.2,p.ends.1,p.ends.2,h]
theorem ends (p:Schedule d x y v f) : f.src=x.map d ∧ f.dst=y.map d := by
  induction p with
  | done u => exact u.ends
  | next u p _ ih =>
    obtain ⟨a,b⟩ := links u p ih.1
    have c := a.trans (Box.src_seq b).symm
    rw [Box.src_seq c,Box.dst_seq c,Box.dst_seq b]
    exact ⟨u.ends.1,ih.2⟩
theorem pre (u:Routes d x y f) (q:Schedule d y z v g) : Schedule d x z v (f≫g) := by
  cases q with
  | done w => exact done (u.seq w)
  | next w p k =>
    obtain ⟨a,b⟩ := links w p k.ends.1
    rw [←Box.assoc (u.ends.2.trans w.ends.1.symm) (a.trans (Box.src_seq b).symm)]
    exact next (u.seq w) p k
theorem seq (p:Schedule d x y v f) (q:Schedule d y z w g) : Schedule d x z (v+w) (f≫g) := by
  induction p with
  | done u => rw [zero_add]; exact pre u q
  | next u i k ih =>
    obtain ⟨a,b⟩ := links u i k.ends.1
    have c := k.ends.2.trans q.ends.1.symm
    rw [Multiset.cons_add,Box.assoc (a.trans (Box.src_seq b).symm) ((Box.dst_seq b).trans c),
      Box.assoc b c]
    exact next u i (ih q)
theorem single (p:Gate d m i) : Schedule d m.ins m.outs {m} i := by
  let a := Routes.refl (S:=S) (lr:=lr) (lt:=lt) d m.ins
  let b := Routes.refl (S:=S) (lr:=lr) (lt:=lt) d m.outs
  have t := next (r:=[]) (by rw [List.append_nil]; exact a) p
    (by rw [List.append_nil]; exact done b)
  simp only [List.map_nil,Box.par_right] at t
  rw [Box.right p.ends.2,Box.left p.ends.1.symm] at t
  exact t
theorem extend (p:Schedule d x y v f) (t:List X) :
    Schedule d (x++t) (y++t) v (f⊗𝟙 (t.map d)) := by
  induction p with
  | done u => exact done (u.par (Routes.refl d t))
  | @next x r y m f i k v u p h ih =>
    obtain ⟨a,b⟩ := links u p h.ends.1
    have u' := u.par (Routes.refl (S:=S) (lr:=lr) (lt:=lt) d t)
    rw [List.append_assoc] at u' ih
    have z :=  next u' p ih
    rw [List.map_append,←Box.par_one,←Box.par_assoc i,
      Box.interchange b (f:=i ⊗ 𝟙 (r.map d)) (h:=𝟙 (t.map d)) (k:=𝟙 (t.map d)) rfl,
      Box.left (f:=𝟙 (t.map d)) (a:=t.map d) rfl,
      Box.interchange (a.trans (Box.src_seq b).symm) (h:=𝟙 (t.map d)) (k:=𝟙 (t.map d)) rfl,
      Box.left (f:=𝟙 (t.map d)) (a:=t.map d) rfl] at z
    exact z
theorem extend_left (p:Schedule d x y v f) (t:List X) :
    Schedule d (t++x) (t++y) v (𝟙 (t.map d) ⊗ f) := by
  have u := Routes.block (S:=S) (lr:=lr) (lt:=lt) d t x
  have w := Routes.block (S:=S) (lr:=lr) (lt:=lt) d y t
  have k := (pre u (p.extend t)).seq (done w)
  have j := Box.natural (𝟙 (t.map d)) f
  rw [p.ends.1,p.ends.2,Box.src_one,Box.dst_one] at j
  rw [add_zero,j,Box.assoc (f:=𝟙 (t.map d) ⊗ f) (g:=χ (t.map d) (y.map d))
    (k:=χ (y.map d) (t.map d)) (by simp [p.ends.2]) rfl,Box.invol,
    Box.right (f:=𝟙 (t.map d) ⊗ f) (a:=t.map d++y.map d) (by simp [p.ends.2])] at k
  exact k
theorem par (p:Schedule d x y v f) (q:Schedule d z r w g) :
    Schedule d (x++z) (y++r) (v+w) (f⊗g) := by
  have k := (p.extend z).seq (q.extend_left y)
  rw [←q.ends.1,←p.ends.2,Box.right_then_left] at k
  exact k
end Schedule
end MST.Diagrams.Free
