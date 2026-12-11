import MST.RouteSteps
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
local infixr:55 " ⋆ " => Operations.comp (ops S lr lt)
inductive Hole (x : X) : List X → List X → Type v
  | here (z) : Hole x (x::z) z
  | pass (a) {w z} : Hole x w z → Hole x (a::w) (a::z)
def pull {x : X} {w z : List X} : Hole x w z → W w (x::z)
  | .here r => I (x::r)
  | .pass a (z:=r) h => K a (pull h) ⋆ C a x r
inductive Single : List X → List X → Type v
  | flip (a b : X) (r : List X) : Single (a::b::r) (b::a::r)
  | shift (a) {w z} : Single w z → Single (a::w) (a::z)
def act {w z : List X} : Single w z → W w z
  | .flip a b r => C a b r
  | .shift a h => K a (act h)
inductive Walk : List X → List X → Type v
  | idn (w : List X) : Walk w w
  | hop {w z} : Single w z → Walk w z
  | joins {w v z} : Walk w v → Walk v z → Walk w z
def walk {w z : List X} : Walk w z → W w z
  | .idn w => I w
  | .hop h => act (S:=S) (lr:=lr) (lt:=lt) d h
  | .joins p q => walk p ⋆ walk q
def under (a:X) {w z : List X} : Walk w z → Walk (a::w) (a::z)
  | .idn _ => .idn _
  | .hop h => .hop (.shift a h)
  | .joins p q => .joins (under a p) (under a q)
local notation "V" => walk (S:=S) (lr:=lr) (lt:=lt) d
local notation "P" => pull (S:=S) (lr:=lr) (lt:=lt) d
local notation "E" => act (S:=S) (lr:=lr) (lt:=lt) d
theorem walk_under (a : X) {w z : List X} (p : Walk w z) : V (under a p) = K a (V p) := by
  induction p with
  | idn w => exact (keep_idle (S:=S) (lr:=lr) (lt:=lt) d a w).symm
  | hop h => rfl
  | joins p q ih jh => change (V (under a p) ⋆ V (under a q)) = K a (V p ⋆ V q); rw [ih,jh,keep_comp]
/-- Trace the same physical token across a real adjacent swap. The other
tokens perform a residual walk; neither matching endpoints nor pure
permutation coherence is assumed. -/
theorem pluck_step {x:X} {a b r : List X} (u : Single a b) (h : Hole x a r) :
    ∃ (r' : List X) (h' : Hole x b r') (v : Walk r r'),
      (E u ⋆ P h') = (P h ⋆ K x (V v)) := by
  induction u generalizing r with
  | flip a b w =>
    cases h with
    | here =>
      refine ⟨_,.pass b (.here w),.idn _,?_⟩
      simp only [act,pull,walk,keep_idle]
      simp only [idle,(laws S lr lt).left]; exact cancel d x b w
    | pass _ h =>
      cases h with
      | here =>
        refine ⟨_,.here _,.idn _,?_⟩
        simp only [act,pull,walk,keep_idle]
        simp only [idle,(laws S lr lt).left,(laws S lr lt).right]
      | @pass _ w r h =>
        refine ⟨_,.pass b (.pass a h),.hop (.flip a b r),?_⟩
        simp only [act,pull,walk,←keep_comp]
        let f := P h
        calc
          _ = (C a b w ⋆ K b (K a f)) ⋆ (K b (C a x r) ⋆ C b x (a::r)) := by simp only [(laws S lr lt).assoc,f]
          _ = (K a (K b f) ⋆ C a b (x::r)) ⋆ (K b (C a x r) ⋆ C b x (a::r)) := by rw [parallel_move]
          _ = K a (K b f) ⋆ ((C a b (x::r) ⋆ K b (C a x r)) ⋆ C b x (a::r)) := by simp only [(laws S lr lt).assoc]
          _ = _ := by rw [braid_tail]; simp only [(laws S lr lt).assoc,f]
  | shift a u ih =>
    cases h with
    | here =>
      refine ⟨_,.here _,.hop u,?_⟩
      simp only [act,pull,walk,idle,(laws S lr lt).left,(laws S lr lt).right]
    | @pass _ w r h =>
      obtain ⟨r',h',v,j⟩ := ih h
      refine ⟨_,.pass a h',under a v,?_⟩
      simp only [act,pull,walk_under]
      rw [←(laws S lr lt).assoc,keep_comp,j,←keep_comp,(laws S lr lt).assoc,←parallel_move,(laws S lr lt).assoc]
end MST.Diagrams.Free.Route
