import MST.Ports
namespace MST.Diagrams
universe u
variable {A R T : Type u}
abbrev Word (A T : Type u) := List (A × T)
def atDate (t : T) (w : List A) : Word A T := w.map (fun a => (a,t))
/-- Raw sorted syntax. Waits are not a component of node labels for channels.
Composition is written in temporal order: seq f g first performs f. -/
inductive Term (sig : Ports.Signature A R) (le : T → T → Prop) : Word A T → Word A T → Type u where
  | id (a) : Term sig le a a
  | event (r : R) (t : T) : Term sig le (atDate t (sig.inputs r)) (atDate t (sig.outputs r))
  | wait (a : A) {t u} (h : le t u) : Term sig le [(a,t)] [(a,u)]
  | exchange (a b : Word A T) : Term sig le (a++b) (b++a)
  | seq {a b c} : Term sig le a b → Term sig le b c → Term sig le a c
  | par {a b c d} : Term sig le a b → Term sig le c d → Term sig le (a++c) (b++d)
variable {sig : Ports.Signature A R} {le : T → T → Prop}
local notation "D" => Term sig le
def changeEnds {a b c d} (hl : a=c) (hr : b=d) (f : D a b) : D c d := hl ▸ hr ▸ f
/-- Typed presentation: no diagram isomorphism is an inference rule. The two
casts in associativity only witness associativity of list concatenation. -/
inductive Eqn (leR : ∀ t, le t t) (leT : ∀ {t u v}, le t u → le u v → le t v) :
    {a b : Word A T} → D a b → D a b → Prop where
  | refl (f : D a b) : Eqn leR leT f f
  | sym {f g : D a b} : Eqn leR leT f g → Eqn leR leT g f
  | trans {f g h : D a b} : Eqn leR leT f g → Eqn leR leT g h → Eqn leR leT f h
  | seq {f f' : D a b} {g g' : D b c} : Eqn leR leT f f' → Eqn leR leT g g' →
      Eqn leR leT (.seq f g) (.seq f' g')
  | par {f f' : D a b} {g g' : D c d} : Eqn leR leT f f' → Eqn leR leT g g' →
      Eqn leR leT (.par f g) (.par f' g')
  | assoc (f : D a b) (g : D b c) (h : D c d) : Eqn leR leT (.seq (.seq f g) h) (.seq f (.seq g h))
  | left (f : D a b) : Eqn leR leT (.seq (.id a) f) f
  | right (f : D a b) : Eqn leR leT (.seq f (.id b)) f
  | par_assoc (f : D a b) (g : D c d) (h : D e k) :
      Eqn leR leT (changeEnds (List.append_assoc ..) (List.append_assoc ..) (.par (.par f g) h)) (.par f (.par g h))
  | par_left (f : D a b) : Eqn leR leT (.par (.id []) f) f
  | par_right (f : D a b) : Eqn leR leT (changeEnds (List.append_nil a) (List.append_nil b) (.par f (.id []))) f
  | par_id (a b : Word A T) : Eqn leR leT (.par (.id a) (.id b)) (.id (a++b))
  | interchange (f : D a b) (g : D b c) (p : D d e) (q : D e k) :
      Eqn leR leT (.seq (.par f p) (.par g q)) (.par (.seq f g) (.seq p q))
  | natural (f : D a b) (g : D c d) :
      Eqn leR leT (.seq (.exchange a c) (.par g f)) (.seq (.par f g) (.exchange b d))
  | invol (a b : Word A T) : Eqn leR leT (.seq (.exchange a b) (.exchange b a)) (.id (a++b))
  | unit_left (a : Word A T) : Eqn leR leT (changeEnds rfl (List.append_nil _) (.exchange [] a)) (.id a)
  | unit_right (a : Word A T) : Eqn leR leT (changeEnds (List.append_nil _) rfl (.exchange a [])) (.id a)
  | hex (a b c : Word A T) : Eqn leR leT (.exchange a (b++c))
      (changeEnds (List.append_assoc ..) (List.append_assoc .. |>.symm)
        (.seq (changeEnds rfl (List.append_assoc ..) (.par (.exchange a b) (.id c))) (.par (.id b) (.exchange a c))))
  | W0 (a : A) (t : T) : Eqn leR leT (.wait a (leR t)) (.id [(a,t)])
  | W1 (a : A) {t u v : T} (h : le t u) (j : le u v) : Eqn leR leT (.seq (.wait a h) (.wait a j)) (.wait a (leT h j))

/-- Count occurrences accepted by any predicate, retaining isolated scalar
events. This is only a sound invariant of the full graph semantics. -/
def count (accept : R → T → Bool) {a b} : D a b → Nat
  | .id _ | .wait .. | .exchange .. => 0
  | .event r t => if accept r t then 1 else 0
  | .seq f g | .par f g => count accept f + count accept g
@[simp] theorem count_cast (accept : R → T → Bool) {a b c d} (p : a=c) (q : b=d) (f : D a b) :
    count accept (changeEnds p q f) = count accept f := by cases p; cases q; rfl

theorem count_invariant (accept : R → T → Bool) {rr tt} {a b} {f g : D a b} (h : Eqn rr tt f g) :
    count accept f = count accept g := by induction h <;> simp_all [count] <;> omega

end MST.Diagrams

