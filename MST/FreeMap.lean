import MST.FreeSyntax
namespace MST.Diagrams.Free
universe u v w
set_option autoImplicit false
variable {A R T : Type u} {S : Ports.Signature A R} {le : T → T → Prop}
variable {H : Word A T → Word A T → Type v} {K : Word A T → Word A T → Type w}
variable {lr : ∀ t,le t t} {lt : ∀ {s t u},le s t→le t u→le s u}
structure Preserves (V : Operations S le H) (U : Operations S le K)
    (f : ∀ {a b}, H a b → K a b) : Prop where
  idn (a) : f (V.idn a) = U.idn a
  atom (r t) : f (V.atom r t) = U.atom r t
  wait (a) {s t} (h:le s t) : f (V.wait a h) = U.wait a h
  exch (a b) : f (V.exch a b) = U.exch a b
  comp {a b c} (x : H a b) (y : H b c) : f (V.comp x y)=U.comp (f x) (f y)
  tens {a b c d} (x : H a b) (y : H c d) : f (V.tens x y)=U.tens (f x) (f y)
def descend (V : Operations S le H) (L : V.Laws lr lt) {a b} : Hom S lr lt a b → H a b :=
  fun x => Quotient.liftOn x (fun p => V.run p) (fun _ _ h => V.sound L h)
theorem descend_preserves (V : Operations S le H) (L : V.Laws lr lt) :
    Preserves (ops S lr lt) V (descend V L) where
  idn _ := rfl
  atom _ _ := rfl
  wait _ _ _ _ := rfl
  exch _ _ := rfl
  comp x y := Quotient.inductionOn₂ x y (fun _ _ => rfl)
  tens x y := Quotient.inductionOn₂ x y (fun _ _ => rfl)
abbrev ArrowMap (Q : Word A T → Word A T → Type v) (H : Word A T → Word A T → Type w) :=
  ∀ {a b}, Q a b → H a b
/-- The algebraic free object is obtained, without assuming graph coherence.
Targets need only their independently specified operations and algebraic laws. -/
theorem unique_extension (V : Operations S le H) (L : V.Laws lr lt) :
    ∃ f : ArrowMap (Hom S lr lt) H, Preserves (ops S lr lt) V f ∧
      ∀ g : ArrowMap (Hom S lr lt) H, Preserves (ops S lr lt) V g → @g=@f := by
  refine ⟨@descend _ _ _ S le H lr lt V L,descend_preserves V L,?_⟩
  intro f hf; funext a b c; induction c using Quotient.inductionOn with | h p =>
  have stop {a b : Word A T} (p : Term S le a b) : f (quote S lr lt p)=V.run p := by
    induction p with
    | id a => exact hf.idn a
    | wait a h => exact hf.wait a h
    | event r t => exact hf.atom r t
    | exchange x y => exact hf.exch x y
    | seq x y ih jh =>
      rw [←ops_seq,hf.comp,ih,jh]; rfl
    | par x y ih jh =>
      rw [←ops_par,hf.tens,ih,jh]; rfl
  exact stop p
end MST.Diagrams.Free
