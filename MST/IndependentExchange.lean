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
variable {f g h k l : Box S lr lt} {a b s : Word A T}
theorem pass (f g:B) :
    ((f ⊗ 𝟙 g.src) ≫ (𝟙 f.dst ⊗ g)) = ((𝟙 f.src ⊗ g) ≫ (f ⊗ 𝟙 g.dst)) :=
  (right_then_left f g).trans (left_then_right f g).symm
theorem pass_block (a:Word A T) (g:B) (s:Word A T) :
    ((χ a g.src ⊗ 𝟙 s) ≫ (g ⊗ 𝟙 (a++s))) =
    ((𝟙 a ⊗ g ⊗ 𝟙 s) ≫ (χ a g.dst ⊗ 𝟙 s)) := by
  have h := congrArg (fun z:B => z ⊗ 𝟙 s) (natural (𝟙 a) g)
  rw [src_one,dst_one] at h
  rw [←par_one,←par_assoc g,←par_assoc (𝟙 a) g,
    interchange (f:=χ a g.src) (g:=g ⊗ 𝟙 a) (h:=𝟙 s) (k:=𝟙 s) rfl rfl,
    interchange (f:=𝟙 a ⊗ g) (g:=χ a g.dst) (h:=𝟙 s) (k:=𝟙 s) rfl rfl,
    left (f:=𝟙 s) (a:=s) rfl]; exact h
theorem cancel_block (a b s:Word A T) :
    ((χ a b ⊗ 𝟙 s) ≫ (χ b a ⊗ 𝟙 s)) = 𝟙 (a++b++s) := by
  rw [interchange (f:=χ a b) (g:=χ b a) (h:=𝟙 s) (k:=𝟙 s) rfl rfl,
    invol,left (f:=𝟙 s) (a:=s) rfl,par_one]
theorem under_seq (a:Word A T) (p:f.dst=g.src) :
    ((𝟙 a ⊗ f) ≫ (𝟙 a ⊗ g)) = (𝟙 a ⊗ (f ≫ g)) := by
  rw [interchange (f:=𝟙 a) (g:=𝟙 a) rfl p,left (f:=𝟙 a) (a:=a) rfl]
/-- Two independent generators, with arbitrary spectator reroutings. The
only hypothesis on the prefix is one pure permutation square. -/
theorem exchange_independent (f g α β z:B) (s:Word A T)
    (p:z.dst=g.src++β.src) (u:α.dst=g.src++s) (v:β.dst=f.src++s)
    (rot : (z ≫ 𝟙 g.src ⊗ β) = ((𝟙 f.src ⊗ α) ≫ χ f.src g.src ⊗ 𝟙 s)) :
    (z ≫ (g ⊗ 𝟙 β.src) ≫ ((𝟙 g.dst ⊗ β) ≫ χ g.dst f.src ⊗ 𝟙 s)
      ≫ (f ⊗ 𝟙 (g.dst++s))) =
    ((f ⊗ 𝟙 α.src) ≫ (𝟙 f.dst ⊗ (α ≫ g ⊗ 𝟙 s))) := by
  have a : (g ⊗ 𝟙 β.src).dst=(𝟙 g.dst ⊗ β).src := rfl
  have b : (𝟙 g.dst ⊗ β).dst=(χ g.dst f.src ⊗ 𝟙 s).src := by simp [v]
  have c : (χ g.dst f.src ⊗ 𝟙 s).dst=(f ⊗ 𝟙 (g.dst++s)).src := by simp
  have e : (𝟙 f.src ⊗ α).dst=(χ f.src g.src ⊗ 𝟙 s).src := by simp [u]
  have h : (χ f.src g.src ⊗ 𝟙 s).dst=(g ⊗ 𝟙 (f.src++s)).src := by simp
  have j : (g ⊗ 𝟙 (f.src++s)).dst=(χ g.dst f.src ⊗ 𝟙 s).src := by simp
  have r : (𝟙 f.src ⊗ g ⊗ 𝟙 s).dst=(χ f.src g.dst ⊗ 𝟙 s).src := by simp
  have k : (χ f.src g.dst ⊗ 𝟙 s).dst=(χ g.dst f.src ⊗ 𝟙 s).src := rfl
  have m : α.dst=(g ⊗ 𝟙 s).src := u
  have n : (𝟙 f.src ⊗ α).dst=(𝟙 f.src ⊗ g ⊗ 𝟙 s).src := by simp [u]
  rw [assoc b c,←assoc a (b.trans (src_seq c).symm),pass g β,v,
    assoc (f:=𝟙 g.src ⊗ β) (g:=g ⊗ 𝟙 (f.src++s)) (by simp [v]) (j.trans (src_seq c).symm),
    ←assoc (f:=z) (g:=𝟙 g.src ⊗ β) p (by rw [src_seq (j.trans (src_seq c).symm)]; simp [v]),
    rot,assoc e (h.trans (src_seq (j.trans (src_seq c).symm)).symm),
    ←assoc h (j.trans (src_seq c).symm),pass_block,assoc r (k.trans (src_seq c).symm),
    ←assoc k c,cancel_block,left (a:=f.src++g.dst++s) (f:=f ⊗ 𝟙 (g.dst++s)) (by simp),
    ←assoc n (by simp),under_seq _ m]
  have t := pass f (α ≫ g ⊗ 𝟙 s)
  rw [src_seq m,dst_seq m,dst_par,dst_one] at t
  exact t.symm
end Box
end MST.Diagrams.Free
