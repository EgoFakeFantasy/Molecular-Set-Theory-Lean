import MST.PureRoutes
namespace MST.Diagrams.Free.Route
universe u v
set_option autoImplicit false
variable {A R T : Type u} {S : Ports.Signature A R} {le : T→T→Prop}
variable {lr : ∀ t,le t t} {lt : ∀ {s t u},le s t→le t u→le s u}
variable {X : Type v} (d : X → A×T)
local notation "K" => keep (S:=S) (lr:=lr) (lt:=lt) d
local notation "C" => cross (S:=S) (lr:=lr) (lt:=lt) d
local notation "I" => idle (S:=S) (lr:=lr) (lt:=lt) d
local notation "V" => walk (S:=S) (lr:=lr) (lt:=lt) d
local notation "E" => act (S:=S) (lr:=lr) (lt:=lt) d
local notation "H" => Hom S lr lt
local infixr:55 " ⋆ " => Operations.comp (ops S lr lt)
local infixr:65 " ⊠ " => Operations.tens (ops S lr lt)
theorem transport_heq {Y : Word A T → Word A T → Type u} {a b c e : Word A T} (l:a=c) (r:b=e) (f:Y a b) :
    HEq (reends Y l r f) f := by cases l; cases r; rfl
theorem tensor_heq {a b c e a' b' c' e' : Word A T} {f:H a b} {g:H c e} {f':H a' b'} {g':H c' e'}
    (a₁:a=a') (b₁:b=b') (c₁:c=c') (d₁:e=e') (ff:HEq f f') (gg:HEq g g') :
    HEq (f⊠g) (f'⊠g') := by subst_vars; rfl
theorem comp_heq {a b c a' b' c' : Word A T} {f:H a b} {g:H b c} {f':H a' b'} {g':H b' c'}
    (a₁:a=a') (b₁:b=b') (c₁:c=c') (ff:HEq f f') (gg:HEq g g') :
    HEq (f⋆g) (f'⋆g') := by subst_vars; rfl
theorem id_heq {a b : Word A T} (e:a=b) : HEq ((ops S lr lt).idn a) ((ops S lr lt).idn b) := by subst_vars; rfl
theorem tens_assocH {a b c e f g : Word A T} (l : H a b) (m : H c e) (r : H f g) :
    HEq ((l⊠m)⊠r) (l⊠(m⊠r)) :=
  (transport_heq (Y:=H) (List.append_assoc ..) (List.append_assoc ..) _).symm.trans (heq_of_eq ((laws S lr lt).par_assoc l m r))
def rightSingle {w z : List X} (j:Single w z) (r:List X) : Single (w++r) (z++r) := match j with
  | .flip a b t => .flip a b (t++r)
  | .shift a j => .shift a (rightSingle j r)
def rightWalk {w z : List X} (j:Walk w z) (r:List X) : Walk (w++r) (z++r) := match j with
  | .idn w => .idn _
  | .hop a => .hop (rightSingle a r)
  | .joins a b => .joins (rightWalk a r) (rightWalk b r)
def leftWalk {w z : List X} (t:List X) (j:Walk w z) : Walk (t++w) (t++z) := match t with
  | [] => j
  | a::s => under a (leftWalk s j)
theorem act_right {w z : List X} (j:Single w z) (r:List X) : HEq (E (rightSingle j r)) (E j ⊠ I r) := by
  induction j with
  | flip a b t =>
    apply HEq.trans _ (tens_assocH ((ops S lr lt).exch [d a] [d b]) (I t) (I r)).symm
    apply tensor_heq rfl rfl (List.map_append ..) (List.map_append ..) HEq.rfl
    exact (id_heq (List.map_append ..)).trans (heq_of_eq ((laws S lr lt).par_id _ _).symm)
  | shift a j ih =>
    apply HEq.trans _ (tens_assocH ((ops S lr lt).idn [d a]) (E j) (I r)).symm
    exact tensor_heq rfl rfl (List.map_append ..) (List.map_append ..) HEq.rfl ih
theorem walk_right {w z : List X} (j:Walk w z) (r:List X) : HEq (V (rightWalk j r)) (V j ⊠ I r) := by
  induction j with
  | idn w => exact (id_heq (List.map_append ..)).trans (heq_of_eq ((laws S lr lt).par_id _ _).symm)
  | hop f => exact act_right d f r
  | joins a b ih jh =>
    apply HEq.trans _ (heq_of_eq (over_comp (V a) (V b) (r.map d)))
    exact comp_heq (List.map_append ..) (List.map_append ..) (List.map_append ..) ih jh
theorem walk_left {w z : List X} (r:List X) (j:Walk w z) : HEq (V (leftWalk r j)) (I r ⊠ V j) := by
  induction r with
  | nil => exact (heq_of_eq ((laws S lr lt).par_left (V j))).symm
  | cons a r ih =>
    rw [leftWalk,walk_under]
    apply HEq.trans (tensor_heq rfl rfl (List.map_append ..) (List.map_append ..) HEq.rfl ih)
    apply HEq.trans (tens_assocH ((ops S lr lt).idn [d a]) (I r) (V j)).symm
    exact heq_of_eq (congrArg (fun f=>f ⊠ V j) ((laws S lr lt).par_id [d a] (r.map d)))
def alongside {w z w' z' : List X} (a:Walk w z) (b:Walk w' z') : Walk (w++w') (z++z') :=
  .joins (rightWalk a w') (leftWalk z b)
theorem walk_tensor {w z w' z' : List X} (p:Walk w z) (q:Walk w' z') : HEq (V (alongside p q)) (V p ⊠ V q) := by
  have h := comp_heq (List.map_append ..) (List.map_append ..) (List.map_append ..)
    (walk_right (S:=S) (lr:=lr) (lt:=lt) d p w') (walk_left d z q)
  apply h.trans; apply heq_of_eq
  rw [(laws S lr lt).interchange]; unfold idle; rw [(laws S lr lt).left,(laws S lr lt).right]
end MST.Diagrams.Free.Route
