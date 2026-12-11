import MSTMath.Serialization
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

namespace Box
def raw {a b} (p:Term S le a b) : B := wrap (Free.quote S lr lt p)
local notation "Q" => raw (lr:=lr) (lt:=lt)
variable {a b c e : Word A T}
@[simp] theorem src_raw (p:Term S le a b) : (Q p).src=a := rfl
@[simp] theorem dst_raw (p:Term S le a b) : (Q p).dst=b := rfl
theorem raw_seq (p:Term S le a b) (q:Term S le b c) : Q (.seq p q) = (Q p ≫ Q q) :=
  (of_seq (Free.quote S lr lt p) (Free.quote S lr lt q)).symm
theorem raw_par (p:Term S le a b) (q:Term S le c e) : Q (.par p q) = (Q p ⊗ Q q) := rfl
theorem raw_id (a:Word A T) : Q (.id (sig:=S) (le:=le) a) = 𝟙 a := rfl
theorem raw_atom (r:R) (t:T) : Q (.event (sig:=S) (le:=le) r t) = E r t := rfl
theorem raw_exchange (a b:Word A T) : Q (.exchange (sig:=S) (le:=le) a b) = χ a b := rfl
theorem raw_wait (a:A) {s t} (h:le s t) : Q (.wait (sig:=S) a h) = W a h := rfl
theorem raw_eq {p q:Term S le a b} (h:Q p=Q q) : Eqn lr lt p q :=
  (quote_eq S lr lt).1 (wrap_eq h)
end Box
open Box
namespace Schedule
local notation "Q" => Box.raw (lr:=lr) (lt:=lt)
variable {a b c e : Word A T}
def TypedSources (S:Ports.Signature A R) (d:X → A × T) (v:Bag R T X) :=
  ∀ m ∈ v, m.outs.map d = atDate m.clock (S.outputs m.tag)

/-- Push waits forward, placing one direct wait at each eventual consumer.
The incoming wait layer is arbitrary; composition therefore handles long
causal wires crossing every intermediate frontier of the raw term. -/
theorem normalize (p:Term S le a b) (h:traceTest p x y v)
    (o:TypedSources S d v) (u:Delay (x.map d) a i) :
    ∃ f j, Schedule d x y v f ∧ Delay (y.map d) b j ∧ (i ≫ Q p)=(f ≫ j) := by
  induction p generalizing i x y v with
  | id a =>
    obtain ⟨_,rfl,rfl⟩ := h
    refine ⟨_,_,done (Routes.refl d y),u,?_⟩
    rw [raw_id,right u.ends.2,left u.ends.1.symm]
  | wait a h' =>
    obtain ⟨_,rfl,rfl⟩ := h
    have j := u.seq (Delay.single a h')
    refine ⟨_,_,done (Routes.refl d y),j,?_⟩
    rw [raw_wait,left j.ends.1.symm]
  | event r t =>
    obtain ⟨_,_,rfl⟩ := h
    have hy := o ⟨r,t,x,y⟩ (Multiset.mem_singleton_self _)
    change y.map d=atDate t (S.outputs r) at hy
    have e : Gate d ⟨r,t,x,y⟩ (i ≫ E r t) := ⟨hy,_,u,rfl⟩
    refine ⟨_,𝟙 (y.map d),single e,?_,?_⟩
    · rw [hy]; exact Delay.refl _
    · rw [raw_atom]; exact (right e.ends.2).symm
  | exchange a b =>
    obtain ⟨x,y,hx,hy,rfl,rfl,rfl⟩ := h
    rw [List.map_append] at u
    obtain ⟨l,r,hl,hr,rfl⟩ := u.split ((List.length_map ..).trans hx)
    rw [List.map_append]
    refine ⟨_,_,done (Routes.block d x y),hr.par hl,?_⟩
    have e := natural l r
    rw [hl.ends.1,hl.ends.2,hr.ends.1,hr.ends.2] at e
    rw [raw_exchange]; exact e.symm
  | @seq a b c p q ih jh =>
    obtain ⟨z,v,w,h,k,rfl⟩ := h
    obtain ⟨f,j,F,J,hp⟩ := ih h (fun m hm=>o m (Multiset.mem_add.2 (.inl hm))) u
    obtain ⟨g,l,G,N,hq⟩ := jh k (fun m hm=>o m (Multiset.mem_add.2 (.inr hm))) J
    refine ⟨_,_,F.seq G,N,?_⟩
    rw [raw_seq,←Box.assoc (f:=i) (g:=Q p) (k:=Q q) u.ends.2 rfl,hp,
      Box.assoc (k:=Q q) (F.ends.2.trans J.ends.1.symm) J.ends.2,hq,
      Box.assoc (F.ends.2.trans G.ends.1.symm) (G.ends.2.trans N.ends.1.symm)]
  | @par a b c e p q ih jh =>
    obtain ⟨x,z,y,r,v,w,h,k,rfl,rfl,rfl⟩ := h
    rw [List.map_append] at u
    obtain ⟨i,j,I,J,rfl⟩ := u.split ((List.length_map ..).trans (test_sized p h).1)
    obtain ⟨f,l,F,M,hp⟩ := ih h (fun m hm=>o m (Multiset.mem_add.2 (.inl hm))) I
    obtain ⟨g,t,G,N,hq⟩ := jh k (fun m hm=>o m (Multiset.mem_add.2 (.inr hm))) J
    rw [List.map_append]
    refine ⟨_,_,F.par G,M.par N,?_⟩
    rw [raw_par,interchange (g:=Q p) (k:=Q q) I.ends.2 J.ends.2,hp,hq,
      interchange (F.ends.2.trans M.ends.1.symm) (G.ends.2.trans N.ends.1.symm)]
end Schedule
end MST.Diagrams.Free
