import MSTMath.TokenBalance
import MST.IndependentExchange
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


namespace Schedule
theorem prefix_step (p:Routes d x (m.ins++r) f) (a:Gate d m i) :
    Schedule d x (m.outs++r) {m} (f≫i⊗𝟙 (r.map d)) :=
  pre p ((single a).extend r)

theorem align_head (p:Routes d x (m.ins++r) f) (a:Gate d m i)
    (q:Schedule d (m.outs++r) y v k)
    (u:Routes d x (m.ins++t) g) (nx:x.Nodup) :
    ∃ h, Schedule d (m.outs++t) y v h ∧
      (f ≫ (i ⊗ 𝟙 (r.map d)) ≫ k) = (g ≫ (i ⊗ 𝟙 (t.map d)) ≫ h) := by
  have pr := (List.perm_append_left_iff _).1 (u.perm.symm.trans p.perm)
  obtain ⟨α,A⟩ := Routes.exists_of_perm (S:=S) (lr:=lr) (lt:=lt) d pr
  have ir := (Routes.refl (S:=S) (lr:=lr) (lt:=lt) d m.ins).par A
  have or' := (Routes.refl (S:=S) (lr:=lr) (lt:=lt) d m.outs).par A
  refine ⟨_,pre or' q,?_⟩
  have e := p.unique (u.seq ir) nx
  have v := Box.pass i α
  rw [A.ends.1,A.ends.2,a.ends.1,a.ends.2] at v
  have b : (𝟙 (m.ins.map d) ⊗ α).dst=(i ⊗ 𝟙 (r.map d)).src := by simp [A.ends.2,a.ends.1]
  have c : (i ⊗ 𝟙 (r.map d)).dst=k.src := by simp [q.ends.1,a.ends.2]
  have l : (i ⊗ 𝟙 (t.map d)).dst=(𝟙 (m.outs.map d) ⊗ α).src := by simp [a.ends.2,A.ends.1]
  rw [e,Box.assoc (u.ends.2.trans ir.ends.1.symm) (b.trans (Box.src_seq c).symm),
    ←Box.assoc b c,←v,Box.assoc l (or'.ends.2.trans q.ends.1.symm)]

theorem flip_then (b:Routes d r (m.ins++z) f) (n:Mark R T X) :
    Routes d (n.outs++r) (m.ins++(n.outs++z))
      ((𝟙 (n.outs.map d) ⊗ f) ≫ χ (n.outs.map d) (m.ins.map d) ⊗ 𝟙 (z.map d)) := by
  have h := (Routes.block (S:=S) (lr:=lr) (lt:=lt) d n.outs m.ins).par (Routes.refl d z)
  rw [List.append_assoc,List.append_assoc] at h
  exact ((Routes.refl d n.outs).par b).seq h

theorem first_square (u:Routes d (m.ins++t) (n.ins++r) k)
    (a:Routes d t (n.ins++z) f) (b:Routes d r (m.ins++z) g)
    (nx:(m.ins++t).Nodup) :
    (k ≫ 𝟙 (n.ins.map d) ⊗ g) =
      ((𝟙 (m.ins.map d) ⊗ f) ≫ χ (m.ins.map d) (n.ins.map d) ⊗ 𝟙 (z.map d)) := by
  have w := (Routes.block (S:=S) (lr:=lr) (lt:=lt) d m.ins n.ins).par (Routes.refl d z)
  rw [List.append_assoc,List.append_assoc] at w
  exact (u.seq ((Routes.refl d n.ins).par b)).unique (((Routes.refl d m.ins).par a).seq w) nx

theorem swap_head {α β o l:Box S lr lt}
    (p:Routes d x (n.ins++r) f) (b:Gate d n j)
    (u:Routes d x (m.ins++t) g) (a:Gate d m i)
    (A:Routes d t (n.ins++z) α) (C:Routes d r (m.ins++z) β)
    (nx:x.Nodup)
    (tail:Schedule d (m.outs++(n.outs++z)) y v l)
    (ho:o=(((𝟙 (n.outs.map d) ⊗ β) ≫ χ (n.outs.map d) (m.ins.map d) ⊗ 𝟙 (z.map d))
      ≫ (i ⊗ 𝟙 ((n.outs++z).map d)) ≫ l)) :
    ∃ h, Schedule d (m.outs++t) y (n ::ₘ v) h ∧
      (f ≫ (j ⊗ 𝟙 (r.map d)) ≫ o) = (g ≫ (i ⊗ 𝟙 (t.map d)) ≫ h) := by
  have F := (prefix_step A b).extend_left m.outs
  have K := F.seq tail
  rw [←Multiset.cons_zero,Multiset.cons_add,zero_add] at K
  refine ⟨_,K,?_⟩
  obtain ⟨k,hk⟩ := Routes.exists_of_perm (S:=S) (lr:=lr) (lt:=lt) d (u.perm.symm.trans p.perm)
  have e := Box.exchange_independent i j α β k (z.map d)
    (by simp [hk.ends.2,b.ends.1,C.ends.1]) (by simp [A.ends.2,b.ends.1])
    (by simp [C.ends.2,a.ends.1])
    (by rw [a.ends.1,b.ends.1]; exact first_square hk A C (u.perm.nodup_iff.1 nx))
  rw [a.ends.1,a.ends.2,b.ends.2,A.ends.1,C.ends.1] at e
  have q := congrArg (fun t => g ≫ (t ≫ l)) e
  rw [p.unique (u.seq hk) nx,ho]
  simp (config := { maxDischargeDepth := 16 }) [Box.assoc,Box.src_seq,Box.dst_seq,hk.ends.1,hk.ends.2,u.ends.2,a.ends.1,a.ends.2,
    b.ends.1,b.ends.2,A.ends.1,A.ends.2,C.ends.1,C.ends.2,tail.ends.1] at q ⊢
  exact q

/-- Expose the specified first event of a second run. Matching it later in
the current run disposes of one independent head at a time, rather than
assuming a canonical topological order. -/
theorem peel (p:Schedule d x y v f) (c:Fresh y v) (eq:v=m ::ₘ w)
    (u:Routes d x (m.ins++t) g) (a:Gate d m i) :
    ∃ h, Schedule d (m.outs++t) y w h ∧
      f=(g ≫ (i ⊗ 𝟙 (t.map d)) ≫ h) := by
  induction p generalizing t g w with
  | done => exact (Multiset.cons_ne_zero eq.symm).elim
  | @next x r y n f j k v p b q ih =>
    have nx := (next p b q).input_nodup c
    rcases Multiset.cons_eq_cons.1 eq with ⟨rfl,rfl⟩ | ⟨_,s,rfl,rfl⟩
    · rw [b.unique a]; exact align_head p a q u nx
    · have sep := c.separate
      rw [add_comm] at sep
      obtain ⟨z,hz,hz'⟩ := rectangle (u.perm.symm.trans p.perm) sep
      obtain ⟨α,A⟩ := Routes.exists_of_perm (S:=S) (lr:=lr) (lt:=lt) d hz
      obtain ⟨β,C⟩ := Routes.exists_of_perm (S:=S) (lr:=lr) (lt:=lt) d hz'
      obtain ⟨l,Hl,hl⟩ := ih c.tail rfl (flip_then C n)
      exact swap_head p b u a A C nx Hl hl

theorem finish (q:Schedule d x y v g) (h:v=0) : Routes d x y g := by
  cases q with
  | done u => exact u
  | next => exact (Multiset.cons_ne_zero h).elim

/-- Coherence of arbitrary schedules with the same bag and named
boundaries. Freshness is derived separately from physical port bijectivity. -/
theorem unique (p:Schedule d x y v f) (q:Schedule d x y v g) (c:Fresh y v) : f=g := by
  induction p generalizing g with
  | done u => exact u.unique (q.finish rfl) (q.input_nodup c)
  | next u a p ih =>
    obtain ⟨_,h,e⟩ := q.peel c rfl u a
    rw [ih h c.tail,e]
end Schedule
end MST.Diagrams.Free
