import MST.AdjacentRoutes
namespace MST.Diagrams.Free
universe u v
set_option autoImplicit false
namespace Route
variable {A R T : Type u} {S : Ports.Signature A R} {le : T→T→Prop}
variable {lr : ∀ t,le t t} {lt : ∀ {s t u},le s t→le t u→le s u}
variable {X : Type v} (d : X → A×T)
abbrev Wire (w z : List X) := Hom S lr lt (w.map d) (z.map d)
def idle (w : List X) : Wire (S:=S) (lr:=lr) (lt:=lt) d w w := (ops S lr lt).idn _
def keep {w z : List X} (a : X) (f : Wire (S:=S) (lr:=lr) (lt:=lt) d w z) :
    Wire (S:=S) (lr:=lr) (lt:=lt) d (a::w) (a::z) := (ops S lr lt).tens ((ops S lr lt).idn [d a]) f
def cross (a b : X) (w : List X) : Wire (S:=S) (lr:=lr) (lt:=lt) d (a::b::w) (b::a::w) :=
  (ops S lr lt).tens ((ops S lr lt).exch [d a] [d b]) ((ops S lr lt).idn (w.map d))
local infixr:55 " ⋆ " => Operations.comp (ops S lr lt)
theorem keep_idle (a : X) (w : List X) : keep (S:=S) (lr:=lr) (lt:=lt) d a (idle (S:=S) (lr:=lr) (lt:=lt) d w) = idle (S:=S) (lr:=lr) (lt:=lt) d (a::w) :=
  (laws S lr lt).par_id [d a] (w.map d)
theorem keep_comp {w v z : List X} (a : X) (f:Wire (S:=S) (lr:=lr) (lt:=lt) d w v) (g:Wire (S:=S) (lr:=lr) (lt:=lt) d v z) :
    (keep (S:=S) (lr:=lr) (lt:=lt) d a f ⋆ keep (S:=S) (lr:=lr) (lt:=lt) d a g) = keep (S:=S) (lr:=lr) (lt:=lt) d a (f ⋆ g) := by
  unfold keep; rw [(laws S lr lt).interchange,(laws S lr lt).left]
theorem cancel (a b : X) (w : List X) :
    (cross (S:=S) (lr:=lr) (lt:=lt) d a b w ⋆ cross (S:=S) (lr:=lr) (lt:=lt) d b a w) = idle (S:=S) (lr:=lr) (lt:=lt) d (a::b::w) := by
  unfold cross; rw [(laws S lr lt).interchange,(laws S lr lt).invol,(laws S lr lt).left]
  exact (laws S lr lt).par_id _ _
theorem keep_twice {w z : List X} (a b : X) (f:Wire (S:=S) (lr:=lr) (lt:=lt) d w z) :
    keep (S:=S) (lr:=lr) (lt:=lt) d a (keep (S:=S) (lr:=lr) (lt:=lt) d b f) = (ops S lr lt).tens ((ops S lr lt).idn [d a,d b]) f := by
  have h := (laws S lr lt).par_assoc ((ops S lr lt).idn [d a]) ((ops S lr lt).idn [d b]) f
  change (ops S lr lt).tens ((ops S lr lt).tens ((ops S lr lt).idn [d a]) ((ops S lr lt).idn [d b])) f = keep (S:=S) (lr:=lr) (lt:=lt) d a (keep (S:=S) (lr:=lr) (lt:=lt) d b f) at h
  rw [(laws S lr lt).par_id] at h; exact h.symm
theorem parallel_move {w z : List X} (a b : X) (f:Wire (S:=S) (lr:=lr) (lt:=lt) d w z) :
    (cross (S:=S) (lr:=lr) (lt:=lt) d a b w ⋆ keep (S:=S) (lr:=lr) (lt:=lt) d b (keep (S:=S) (lr:=lr) (lt:=lt) d a f)) = (keep (S:=S) (lr:=lr) (lt:=lt) d a (keep (S:=S) (lr:=lr) (lt:=lt) d b f) ⋆ cross (S:=S) (lr:=lr) (lt:=lt) d a b z) := by
  rw [keep_twice,keep_twice]
  exact disjoint_routes lr lt ((ops S lr lt).exch [d a] [d b]) f
local notation "K" => keep (S:=S) (lr:=lr) (lt:=lt) d
local notation "Xc" => cross (S:=S) (lr:=lr) (lt:=lt) d
def over {a b : Word A T} (f : Hom S lr lt a b) (w : Word A T) :
    Hom S lr lt (a++w) (b++w) := (ops S lr lt).tens f ((ops S lr lt).idn w)
theorem over_comp {a b c : Word A T} (f:Hom S lr lt a b) (g:Hom S lr lt b c) (w : Word A T) :
    (over (lr:=lr) (lt:=lt) f w ⋆ over (lr:=lr) (lt:=lt) g w) = over (lr:=lr) (lt:=lt) (f ⋆ g) w := by
  unfold over; rw [(laws S lr lt).interchange,(laws S lr lt).left]
theorem front_over (a b c : X) (w : List X) :
    over (lr:=lr) (lt:=lt) (frontSwap (S:=S) lr lt (d a) (d b) (d c)) (w.map d) = Xc a b (c::w) := by
  have h := (laws S lr lt).par_assoc ((ops S lr lt).exch [d a] [d b]) ((ops S lr lt).idn [d c]) ((ops S lr lt).idn (w.map d))
  change over (lr:=lr) (lt:=lt) (frontSwap (S:=S) lr lt (d a) (d b) (d c)) (w.map d) = (ops S lr lt).tens ((ops S lr lt).exch [d a] [d b]) ((ops S lr lt).tens ((ops S lr lt).idn [d c]) ((ops S lr lt).idn (w.map d))) at h
  rw [(laws S lr lt).par_id] at h; exact h
theorem back_over (a b c : X) (w : List X) :
    over (lr:=lr) (lt:=lt) (backSwap (S:=S) lr lt (d a) (d b) (d c)) (w.map d) = K a (Xc b c w) := by
  exact (laws S lr lt).par_assoc ((ops S lr lt).idn [d a]) ((ops S lr lt).exch [d b] [d c]) ((ops S lr lt).idn (w.map d))
theorem braid_tail (a b c : X) (w : List X) :
    ((Xc a b (c::w) ⋆ K b (Xc a c w)) ⋆ Xc b c (a::w)) =
    (K a (Xc b c w) ⋆ (Xc a c (b::w) ⋆ K c (Xc a b w))) := by
  have h := congrArg (fun f => over (lr:=lr) (lt:=lt) f (w.map d)) (typed_braid (S:=S) lr lt (d a) (d b) (d c))
  simp only [←over_comp (lr:=lr) (lt:=lt),front_over d,back_over d] at h
  exact h
end Route
end MST.Diagrams.Free
