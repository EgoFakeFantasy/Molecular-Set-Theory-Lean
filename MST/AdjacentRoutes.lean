import MST.FreeMap
namespace MST.Diagrams.Free
universe u
set_option autoImplicit false
variable {A R T : Type u} {S : Ports.Signature A R} {le : T→T→Prop}
variable (lr : ∀ t,le t t) (lt : ∀ {s t u},le s t→le t u→le s u)
def frontSwap (x y z : A×T) : Hom S lr lt [x,y,z] [y,x,z] :=
  (ops S lr lt).tens ((ops S lr lt).exch [x] [y]) ((ops S lr lt).idn [z])
def backSwap (x y z : A×T) : Hom S lr lt [x,y,z] [x,z,y] :=
  (ops S lr lt).tens ((ops S lr lt).idn [x]) ((ops S lr lt).exch [y] [z])
/-- The typed braid relation from a single naturality square and two hexagons.
It is not inferred by assuming a graph presentation theorem. -/
theorem typed_braid (x y z : A×T) :
    (ops S lr lt).comp ((ops S lr lt).comp (frontSwap (S:=S) lr lt x y z) (backSwap lr lt y x z)) (frontSwap lr lt y z x) =
    (ops S lr lt).comp (backSwap lr lt x y z) ((ops S lr lt).comp (frontSwap lr lt x z y) (backSwap lr lt z x y)) := by
  have n := (laws S lr lt).natural ((ops S lr lt).idn [x]) ((ops S lr lt).exch [y] [z])
  have h₁ := (laws S lr lt).hex [x] [y] [z]
  have h₂ := (laws S lr lt).hex [x] [z] [y]
  change (ops S lr lt).exch [x] ([y]++[z]) = (ops S lr lt).comp _ _ at h₁
  change (ops S lr lt).exch [x] ([z]++[y]) = (ops S lr lt).comp _ _ at h₂
  rw [h₁,h₂] at n; exact n
theorem disjoint_routes {a b c d : Word A T} (f : Hom S lr lt a b) (g : Hom S lr lt c d) :
    (ops S lr lt).comp ((ops S lr lt).tens f ((ops S lr lt).idn c)) ((ops S lr lt).tens ((ops S lr lt).idn b) g) =
    (ops S lr lt).comp ((ops S lr lt).tens ((ops S lr lt).idn a) g) ((ops S lr lt).tens f ((ops S lr lt).idn d)) := by
  rw [(laws S lr lt).interchange,(laws S lr lt).interchange,(laws S lr lt).right,(laws S lr lt).left,(laws S lr lt).right,(laws S lr lt).left]
end MST.Diagrams.Free
