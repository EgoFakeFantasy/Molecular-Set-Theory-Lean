import MST.BlockRoutes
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

namespace Box
variable {a b c e : Word A T} {f g : Box S lr lt}
def pause (s:A) {t t':T} (h:le t t') : B := wrap ((O).wait s h)
def atom (r:R) (t:T) : B := wrap ((O).atom r t)
local notation "W" => pause (S:=S) (lr:=lr) (lt:=lt)
@[simp] theorem src_pause (s:A) {t t':T} (h:le t t') : (W s h).src=[(s,t)] := rfl
@[simp] theorem dst_pause (s:A) {t t':T} (h:le t t') : (W s h).dst=[(s,t')] := rfl
theorem zero_wait (s:A) (t:T) : W s (lr t) = 𝟙 [(s,t)] := congrArg wrap ((L).W0 s t)
theorem add_wait (s:A) {t t' t'':T} (h:le t t') (k:le t' t'') :
    (W s h ≫ W s k) = W s (lt h k) :=
  (of_seq _ _).trans (congrArg wrap ((L).W1 s h k))
/-- Wordwise direct waiting: independent per-position waits from a wire's
own production date to the current date at its consumer. -/
inductive Delay : Word A T → Word A T → B → Prop where
  | nil : Delay [] [] (𝟙 [])
  | cons {a b : Word A T} {f:B} (s:A) {t t':T} (h:le t t') :
      Delay a b f → Delay ((s,t)::a) ((s,t')::b) (W s h ⊗ f)
namespace Delay
theorem ends (p:Delay a b f) : f.src=a ∧ f.dst=b := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons s h _ ih => simp [ih.1,ih.2]
theorem unique (p:Delay a b f) (q:Delay a b g) : f=g := by
  induction p generalizing g with
  | nil => cases q; rfl
  | cons s h _ ih => cases q with | cons _ _ q => rw [ih q]
theorem refl (a:Word A T) : Delay a a (𝟙 a) := by
  induction a with
  | nil => exact .nil
  | cons x a ih =>
    obtain ⟨s,t⟩ := x
    have v := cons s (lr t) ih
    rw [zero_wait,par_one] at v; exact v
theorem single (s:A) {t t':T} (h:le t t') : Delay [(s,t)] [(s,t')] (W s h) := by
  have v := cons s h (refl (S:=S) (lr:=lr) (lt:=lt) [])
  rw [par_right] at v; exact v
theorem seq (p:Delay a b f) (q:Delay b c g) : Delay a c (f≫g) := by
  induction p generalizing c g with
  | nil =>
    cases q
    rw [left (f:=𝟙 []) (a:=[]) rfl]; exact .nil
  | @cons a b f s t t' h p ih =>
    cases q with
    | @cons _ c g _ _ t'' k q =>
      rw [interchange (f:=W s h) (g:=W s k) rfl (p.ends.2.trans q.ends.1.symm),add_wait]
      exact cons s _ (ih q)
theorem par (p:Delay a b f) (q:Delay c e g) : Delay (a++c) (b++e) (f⊗g) := by
  induction p with
  | nil => rw [par_left]; exact q
  | cons s h _ ih => rw [par_assoc]; exact cons s h ih
theorem split (p:Delay (a++c) (b++e) f) (h:a.length=b.length) :
    ∃ i j, Delay a b i ∧ Delay c e j ∧ f=(i⊗j) := by
  induction a generalizing b f with
  | nil =>
    cases b with
    | nil => exact ⟨_,_,nil,p,(par_left f).symm⟩
    | cons => contradiction
  | cons a r ih =>
    cases b with
    | nil => contradiction
    | cons b u =>
      cases p with
      | cons s w p =>
        obtain ⟨i,j,hi,hj,rfl⟩ := ih p (Nat.succ.inj h)
        exact ⟨_,_,cons s w hi,hj,(par_assoc ..).symm⟩
end Delay
end Box
end MST.Diagrams.Free
