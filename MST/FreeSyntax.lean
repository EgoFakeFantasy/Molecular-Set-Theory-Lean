import MST.Interpretation
namespace MST.Diagrams.Free
universe u v
set_option autoImplicit false
variable {A R T : Type u} (S : Ports.Signature A R) {le : T → T → Prop}
variable (lr : ∀ t,le t t) (lt : ∀ {s t u},le s t→le t u→le s u)
def congruence (a b : Word A T) : Setoid (Term S le a b) where
  r := Eqn lr lt
  iseqv := ⟨.refl, .sym, .trans⟩
def Hom (a b : Word A T) := Quotient (congruence S lr lt a b)
def quote {a b : Word A T} (p : Term S le a b) : Hom S lr lt a b := Quotient.mk _ p
theorem quote_eq {a b : Word A T} {p q : Term S le a b} :
    quote S lr lt p=quote S lr lt q ↔ Eqn lr lt p q := ⟨Quotient.exact (s:=congruence S lr lt _ _),Quotient.sound (s:=congruence S lr lt _ _)⟩
def ops : Operations S le (Hom S lr lt) where
  idn a := quote S lr lt (.id a)
  atom r t := quote S lr lt (.event r t)
  wait a _ _ h := quote S lr lt (.wait a h)
  exch a b := quote S lr lt (.exchange a b)
  comp x y := Quotient.liftOn₂ x y (fun p q => quote S lr lt (.seq p q))
    (fun _ _ _ _ h k => Quotient.sound (Eqn.seq h k))
  tens x y := Quotient.liftOn₂ x y (fun p q => quote S lr lt (.par p q))
    (fun _ _ _ _ h k => Quotient.sound (Eqn.par h k))
theorem quote_cast {a b c d : Word A T} (h:a=c) (k:b=d) (p:Term S le a b) :
    reends (Hom S lr lt) h k (quote S lr lt p)=quote S lr lt (changeEnds h k p) := by cases h; cases k; rfl
theorem ops_id (a : Word A T) : (ops S lr lt).idn a=quote S lr lt (.id a) := rfl
theorem ops_exchange (a b : Word A T) : (ops S lr lt).exch a b=quote S lr lt (.exchange a b) := rfl
theorem ops_seq {a b c : Word A T} (f:Term S le a b) (g:Term S le b c) :
    (ops S lr lt).comp (quote S lr lt f) (quote S lr lt g) = quote S lr lt (.seq f g) := rfl
theorem ops_par {a b c d : Word A T} (f:Term S le a b) (g:Term S le c d) :
    (ops S lr lt).tens (quote S lr lt f) (quote S lr lt g) = quote S lr lt (.par f g) := rfl
theorem laws : (ops S lr lt).Laws lr lt where
  assoc f g j := by induction f using Quotient.inductionOn with | h f => induction g using Quotient.inductionOn with | h g => induction j using Quotient.inductionOn with | h j => exact (quote_eq S lr lt).2 (.assoc f g j)
  left f := by induction f using Quotient.inductionOn with | h f => exact (quote_eq S lr lt).2 (.left f)
  right f := by induction f using Quotient.inductionOn with | h f => exact (quote_eq S lr lt).2 (.right f)
  par_assoc f g j := by
    induction f using Quotient.inductionOn with | h f =>
    induction g using Quotient.inductionOn with | h g =>
    induction j using Quotient.inductionOn with | h j =>
    change reends _ _ _ (quote S lr lt (.par (.par f g) j))=_
    rw [quote_cast]; exact (quote_eq S lr lt).2 (.par_assoc f g j)
  par_left f := by induction f using Quotient.inductionOn with | h f => exact (quote_eq S lr lt).2 (.par_left f)
  par_right f := by
    induction f using Quotient.inductionOn with | h f =>
    change reends _ _ _ (quote S lr lt (.par f (.id [])))=_
    rw [quote_cast]; exact (quote_eq S lr lt).2 (.par_right f)
  par_id a b := (quote_eq S lr lt).2 (.par_id a b)
  interchange f g p q := by
    induction f using Quotient.inductionOn with | h f =>
    induction g using Quotient.inductionOn with | h g =>
    induction p using Quotient.inductionOn with | h p =>
    induction q using Quotient.inductionOn with | h q =>
    exact (quote_eq S lr lt).2 (.interchange f g p q)
  natural f g := by induction f using Quotient.inductionOn with | h f => induction g using Quotient.inductionOn with | h g => exact (quote_eq S lr lt).2 (.natural f g)
  invol a b := (quote_eq S lr lt).2 (.invol a b)
  unit_left a := by
    change reends _ _ _ (quote S lr lt (.exchange [] a))=_
    rw [quote_cast]; exact (quote_eq S lr lt).2 (.unit_left a)
  unit_right a := by
    change reends _ _ _ (quote S lr lt (.exchange a []))=_
    rw [quote_cast]; exact (quote_eq S lr lt).2 (.unit_right a)
  hex a b c := by
    simp only [ops_exchange,ops_id,ops_seq,ops_par,quote_cast]
    exact (quote_eq S lr lt).2 (.hex a b c)
  W0 a t := (quote_eq S lr lt).2 (.W0 a t)
  W1 a _ _ _ h k := (quote_eq S lr lt).2 (.W1 a h k)
theorem evaluates_to_quote {a b : Word A T} (p : Term S le a b) :
    (ops S lr lt).run p = quote S lr lt p := by
  induction p with
  | id | event | wait | exchange => rfl
  | seq p q h k | par p q h k => simp only [Operations.run,h,k]; rfl
/-- Equational completeness for all algebraic interpretations. This quotient
is built from raw equations; identification with graph isomorphism is a
separate geometric theorem. -/
theorem all_interpretations {a b : Word A T} (p q : Term S le a b) :
    Eqn lr lt p q ↔ ∀ (H : Word A T → Word A T → Type u) (V : Operations S le H),
      V.Laws lr lt → V.run p=V.run q := by
  constructor
  · intro e H V L; exact V.sound L e
  · intro all; apply (quote_eq S lr lt).1
    rw [←evaluates_to_quote,←evaluates_to_quote]; exact all _ _ (laws S lr lt)
end MST.Diagrams.Free
