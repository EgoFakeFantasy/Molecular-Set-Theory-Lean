import MST.RouteTensor
noncomputable section
namespace MST.Diagrams.Free
universe u v
set_option autoImplicit false
variable {A R T : Type u} {S : Ports.Signature A R} {le : T → T → Prop}
variable {lr : ∀ t,le t t} {lt : ∀ {s t u},le s t→le t u→le s u}

/-- A packed arrow of the original term quotient. Wrapping it lets us
rewrite associativity of words before taking any dependent transports.
Composition will only be used with a proved matching intermediate word. -/
structure Box (S : Ports.Signature A R) (lr : ∀ t, le t t)
    (lt : ∀ {s t u}, le s t → le t u → le s u) where
  src : Word A T
  dst : Word A T
  arrow : Hom S lr lt src dst

namespace Box
variable {a b c e : Word A T}
def wrap (f : Hom S lr lt a b) : Box S lr lt := ⟨a,b,f⟩
def one (a : Word A T) : Box S lr lt := wrap ((ops S lr lt).idn a)
def swap (a b : Word A T) : Box S lr lt := wrap ((ops S lr lt).exch a b)
def par (f g : Box S lr lt) := wrap ((ops S lr lt).tens f.arrow g.arrow)
def seq (f g : Box S lr lt) : Box S lr lt := by
  classical
  exact if h : f.dst = g.src then wrap ((ops S lr lt).comp f.arrow
    (reends (Hom S lr lt) h.symm rfl g.arrow)) else one []
local notation "B" => Box S lr lt
local notation "H" => Hom S lr lt
local notation "O" => ops S lr lt
local notation "L" => laws S lr lt
local notation "𝟙" => Box.one (S:=S) (lr:=lr) (lt:=lt)
local notation "χ" => Box.swap (S:=S) (lr:=lr) (lt:=lt)
local infixr:55 " ≫ " => Box.seq
local infixr:65 " ⊗ " => Box.par

theorem wrap_heq {f : H a b} {g : H c e} (l:a=c) (r:b=e) (k:HEq f g) :
    wrap f = wrap g := by subst_vars; rfl
theorem wrap_eq {f g : H a b} (q:wrap f=wrap g) : f=g :=
  eq_of_heq (Box.mk.inj q).2.2
theorem of_seq (f : H a b) (g : H b c) : (wrap f ≫ wrap g) = wrap ((O).comp f g) := by
  unfold seq; rw [dif_pos (show (wrap f).dst=(wrap g).src from rfl)]; rfl
theorem of_par (f:H a b) (g:H c e) : (wrap f ⊗ wrap g) = wrap ((O).tens f g) := rfl
@[simp] theorem src_wrap (f : H a b) : (wrap f).src=a := rfl
@[simp] theorem dst_wrap (f : H a b) : (wrap f).dst=b := rfl
@[simp] theorem src_one (a : Word A T) : (𝟙 a).src=a := rfl
@[simp] theorem dst_one (a : Word A T) : (𝟙 a).dst=a := rfl
@[simp] theorem src_swap (a b : Word A T) : (χ a b).src=a++b := rfl
@[simp] theorem dst_swap (a b : Word A T) : (χ a b).dst=b++a := rfl
@[simp] theorem src_par (f g:B) : (f ⊗ g).src=f.src++g.src := rfl
@[simp] theorem dst_par (f g:B) : (f ⊗ g).dst=f.dst++g.dst := rfl
theorem src_seq {f g:B} (h:f.dst=g.src) : (f ≫ g).src=f.src := by
  unfold seq; rw [dif_pos h]; rfl
theorem dst_seq {f g:B} (h:f.dst=g.src) : (f ≫ g).dst=g.dst := by
  unfold seq; rw [dif_pos h]; rfl
theorem left {f:B} {a:Word A T} (h:a=f.src) : (𝟙 a ≫ f) = f := by
  subst a; cases f with
  | mk x y f => change (wrap ((O).idn x) ≫ wrap f) = wrap f; rw [of_seq,(L).left]
theorem right {f:B} {a:Word A T} (h:f.dst=a) : (f ≫ 𝟙 a) = f := by
  subst a; cases f with
  | mk x y f => change (wrap f ≫ wrap ((O).idn y)) = wrap f; rw [of_seq,(L).right]
theorem assoc {f g k:B} (h:f.dst=g.src) (j:g.dst=k.src) : ((f ≫ g) ≫ k) = (f ≫ g ≫ k) := by
  rcases f with ⟨a,b,f⟩; rcases g with ⟨c,e,g⟩; rcases k with ⟨r,t,k⟩
  change b=c at h; change e=r at j; subst c r
  change ((wrap f ≫ wrap g) ≫ wrap k) = (wrap f ≫ wrap g ≫ wrap k)
  rw [of_seq,of_seq,of_seq,of_seq,(L).assoc]
theorem par_assoc (f g k:B) : ((f ⊗ g) ⊗ k) = (f ⊗ g ⊗ k) :=
  wrap_heq (List.append_assoc ..) (List.append_assoc ..) (Route.tens_assocH f.arrow g.arrow k.arrow)
@[simp] theorem par_one (a b:Word A T) : (𝟙 a ⊗ 𝟙 b) = 𝟙 (a++b) :=
  congrArg wrap ((L).par_id a b)
@[simp] theorem par_left (f:B) : (𝟙 [] ⊗ f) = f := congrArg wrap ((L).par_left f.arrow)
@[simp] theorem par_right (f:B) : (f ⊗ 𝟙 []) = f := by
  exact (wrap_heq (List.append_nil _) (List.append_nil _)
    (Route.transport_heq _ _ _).symm).trans (congrArg wrap ((L).par_right f.arrow))
theorem interchange {f g h k:B} (p:f.dst=g.src) (q:h.dst=k.src) :
    ((f ⊗ h) ≫ (g ⊗ k)) = ((f ≫ g) ⊗ (h ≫ k)) := by
  rcases f with ⟨a,b,f⟩; rcases g with ⟨c,e,g⟩
  rcases h with ⟨i,j,h⟩; rcases k with ⟨l,m,k⟩
  change b=c at p; change j=l at q; subst c l
  change ((wrap f ⊗ wrap h) ≫ (wrap g ⊗ wrap k)) = ((wrap f ≫ wrap g) ⊗ (wrap h ≫ wrap k))
  rw [of_par,of_par,of_seq,of_seq,of_seq,of_par,(L).interchange]
theorem natural (f g:B) :
    (χ f.src g.src ≫ (g ⊗ f)) = ((f ⊗ g) ≫ χ f.dst g.dst) := by
  change (wrap ((O).exch _ _) ≫ wrap ((O).tens g.arrow f.arrow)) =
    (wrap ((O).tens f.arrow g.arrow) ≫ wrap ((O).exch _ _))
  rw [of_seq,of_seq,(L).natural]
theorem invol (a b:Word A T) : (χ a b ≫ χ b a) = 𝟙 (a++b) :=
  (of_seq _ _).trans (congrArg wrap ((L).invol a b))
theorem cast_eq {f:H a b} (h:a=c) (j:b=e) :
    wrap (reends H h j f) = wrap f := by cases h; cases j; rfl
@[simp] theorem unit_left (a:Word A T) : χ [] a = 𝟙 a :=
  (cast_eq _ _).symm.trans (congrArg wrap ((L).unit_left a))
@[simp] theorem unit_right (a:Word A T) : χ a [] = 𝟙 a :=
  (cast_eq _ _).symm.trans (congrArg wrap ((L).unit_right a))
theorem hex (a b c:Word A T) :
    χ a (b++c) = ((χ a b ⊗ 𝟙 c) ≫ (𝟙 b ⊗ χ a c)) := by
  unfold swap one
  rw [(L).hex,cast_eq,←of_seq,cast_eq,←of_par,←of_par]
end Box
end MST.Diagrams.Free
