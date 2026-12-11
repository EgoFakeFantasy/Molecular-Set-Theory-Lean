import MST.Pluck
namespace MST.Diagrams.Free.Route
universe u v
set_option autoImplicit false
variable {A R T : Type u} {S : Ports.Signature A R} {le : T→T→Prop}
variable {lr : ∀ t,le t t} {lt : ∀ {s t u},le s t→le t u→le s u}
variable {X : Type v} (d : X → A×T)
local notation "K" => keep (S:=S) (lr:=lr) (lt:=lt) d
local notation "C" => cross (S:=S) (lr:=lr) (lt:=lt) d
local notation "I" => idle (S:=S) (lr:=lr) (lt:=lt) d
local notation "W" => Wire (S:=S) (lr:=lr) (lt:=lt) d
local notation "V" => walk (S:=S) (lr:=lr) (lt:=lt) d
local notation "P" => pull (S:=S) (lr:=lr) (lt:=lt) d
local infixr:55 " ⋆ " => Operations.comp (ops S lr lt)
def push {x : X} {w z : List X} : Hole x w z → W (x::z) w
  | .here r => I (x::r)
  | .pass a (z:=r) h => C x a r ⋆ K a (push h)
local notation "B" => push (S:=S) (lr:=lr) (lt:=lt) d
theorem pull_push {x:X} {w z : List X} (h : Hole x w z) : (P h ⋆ B h) = I w := by
  induction h with
  | here => apply (laws S lr lt).left
  | @pass b w z h ih =>
    simp only [pull,push,(laws S lr lt).assoc]
    rw [←(laws S lr lt).assoc (C b x z),cancel]
    change (K b (P h) ⋆ ((ops S lr lt).idn _ ⋆ K b (B h)))=_
    rw [(laws S lr lt).left,keep_comp,ih,keep_idle]
theorem pluck_walk {x:X} {u v r : List X} (p : Walk u v) (h : Hole x u r) :
    ∃ (t : List X) (h' : Hole x v t) (q : Walk r t), (V p ⋆ P h') = (P h ⋆ K x (V q)) := by
  induction p generalizing r with
  | idn u =>
    refine ⟨_,h,.idn _,?_⟩
    simp only [walk,keep_idle]; simp only [idle,(laws S lr lt).left,(laws S lr lt).right]
  | hop f => exact pluck_step d f h
  | joins f g ih jh =>
    obtain ⟨_,hh,v,e⟩ := ih h
    obtain ⟨_,kk,z,e'⟩ := jh hh
    refine ⟨_,kk,.joins v z,?_⟩
    change ((V f ⋆ V g) ⋆ P kk) = (P h ⋆ K x (V v ⋆ V z))
    rw [(laws S lr lt).assoc,e',←(laws S lr lt).assoc,e,(laws S lr lt).assoc,keep_comp]
theorem Single.permutation {w z : List X} (f : Single w z) : w.Perm z := by
  induction f with
  | flip a b w => exact .swap b a w
  | shift a _ h => exact h.cons a
theorem Walk.permutation {w z : List X} (f : Walk w z) : w.Perm z := by
  induction f with
  | idn => exact .refl _
  | hop s => exact s.permutation
  | joins _ _ ih jh => exact ih.trans jh
theorem Hole.member {x:X} {w z : List X} (h : Hole x w z) : x ∈ w := by
  induction h with | here => simp | pass _ _ h => exact List.mem_cons_of_mem _ h
theorem hole_unique {x:X} {w r t : List X} (hn : w.Nodup) (g : Hole x w r) (h : Hole x w t) :
    (⟨r,g⟩ : (r : List X) × Hole x w r) = ⟨t,h⟩ := by
  induction g generalizing t with
  | here w =>
    cases h with
    | here => rfl
    | pass _ h => exact (List.nodup_cons.1 hn).1 h.member |>.elim
  | pass b g ih =>
    cases h with
    | here => exact (List.nodup_cons.1 hn).1 g.member |>.elim
    | pass _ h =>
      have e := ih (List.nodup_cons.1 hn).2 h
      obtain ⟨rfl,he⟩ := Sigma.mk.inj e
      have := eq_of_heq he; subst h; rfl
private theorem empty_path {w z : List X} (p : Walk w z) (h:w=[]) :
    ∃ _k : z=[], HEq (V p) (I []) := by
  induction p with
  | idn => subst_vars; exact ⟨rfl,HEq.rfl⟩
  | hop s => cases s <;> contradiction
  | joins p q ih jh =>
    subst_vars
    obtain ⟨rfl,a⟩ := ih rfl; obtain ⟨rfl,b⟩ := jh rfl
    refine ⟨rfl,heq_of_eq ?_⟩
    change (V p ⋆ V q)=I []
    rw [eq_of_heq a,eq_of_heq b]; exact (laws S lr lt).left _
/-- Any two actual sequences of adjacent exchanges of the same distinct
physical wire names with the same endpoints agree in the original quotient.
The interpreted object labels may coincide. -/
theorem route_coherence {w z : List X} (nod : w.Nodup) (p q : Walk w z) : V p=V q := by
  induction w generalizing z with
  | nil =>
    obtain ⟨rfl,h⟩ := empty_path (S:=S) (lr:=lr) (lt:=lt) d p rfl
    exact (eq_of_heq h).trans (eq_of_heq (empty_path (S:=S) (lr:=lr) (lt:=lt) d q rfl).choose_spec).symm
  | cons x w ih =>
    obtain ⟨r,h,f,ef⟩ := pluck_walk (S:=S) (lr:=lr) (lt:=lt) d p (.here w)
    obtain ⟨t,k,g,eg⟩ := pluck_walk (S:=S) (lr:=lr) (lt:=lt) d q (.here w)
    have unique := hole_unique (p.permutation.nodup_iff.1 nod) h k
    obtain ⟨rfl,hh⟩ := Sigma.mk.inj unique
    have := eq_of_heq hh; subst k
    rw [ih (List.nodup_cons.1 nod).2 f g] at ef
    have eqn := congrArg (fun a => a ⋆ B h) (ef.trans eg.symm)
    simp only [(laws S lr lt).assoc,pull_push,idle,(laws S lr lt).right] at eqn
    exact eqn
end MST.Diagrams.Free.Route
