import MST.DiagramSyntax
namespace MST.Diagrams
universe u v
variable {A R T : Type u} {sig : Ports.Signature A R} {le : T → T → Prop}
set_option autoImplicit false
/-- Target hom-sets pulled back to words by the chosen interpretation of
the object generators. The six operations are independent of raw syntax. -/
structure Operations (sig : Ports.Signature A R) (le : T → T → Prop)
    (H : Word A T → Word A T → Type v) where
  idn : (a : (Word A T)) → H a a
  atom : (r : R) → (t : T) → H (atDate t (sig.inputs r)) (atDate t (sig.outputs r))
  wait : (a : A) → {t u : T} → le t u → H [(a,t)] [(a,u)]
  exch : (a b : (Word A T)) → H (a++b) (b++a)
  comp : {a b c : (Word A T)} → H a b → H b c → H a c
  tens : {a b c d : (Word A T)} → H a b → H c d → H (a++c) (b++d)
variable {H : (Word A T) → (Word A T) → Type v}
def reends (X : (Word A T) → (Word A T) → Type v) {a b c d : (Word A T)} (h:a=c) (k:b=d) (f:X a b) : X c d := h ▸ k ▸ f
namespace Operations
variable (V : Operations sig le H)
def run (V : Operations sig le H) {a b : (Word A T)} : Term sig le a b → H a b
  | .id a => V.idn a
  | .wait a h => V.wait a h
  | .event r t => V.atom r t
  | .exchange a b => V.exch a b
  | .seq p q => V.comp (V.run p) (V.run q)
  | .par p q => V.tens (V.run p) (V.run q)
@[simp] theorem run_cast {a b c d : (Word A T)} (h:a=c) (k:b=d) (p:Term sig le a b) :
    V.run (changeEnds h k p) = reends H h k (V.run p) := by cases h; cases k; rfl
/-- Only the target's actual category, tensor, symmetry and waiting equations:
no graph or universal property is a field of this predicate. -/
structure Laws (V : Operations sig le H) (lr : ∀ t,le t t) (lt : ∀ {s t u},le s t→le t u→le s u) : Prop where
  assoc {a b c d} (f:H a b) (g:H b c) (j:H c d) : V.comp (V.comp f g) j = V.comp f (V.comp g j)
  left {a b} (f:H a b) : V.comp (V.idn a) f=f
  right {a b} (f:H a b) : V.comp f (V.idn b)=f
  par_assoc {a b c d e k} (f:H a b) (g:H c d) (j:H e k) :
    reends H (List.append_assoc ..) (List.append_assoc ..) (V.tens (V.tens f g) j)=V.tens f (V.tens g j)
  par_left {a b} (f:H a b) : V.tens (V.idn []) f=f
  par_right {a b} (f:H a b) : reends H (List.append_nil a) (List.append_nil b) (V.tens f (V.idn []))=f
  par_id (a b : (Word A T)) : V.tens (V.idn a) (V.idn b)=V.idn (a++b)
  interchange {a b c d e k} (f:H a b) (g:H b c) (p:H d e) (q:H e k) :
    V.comp (V.tens f p) (V.tens g q)=V.tens (V.comp f g) (V.comp p q)
  natural {a b c d} (f:H a b) (g:H c d) :
    V.comp (V.exch a c) (V.tens g f)=V.comp (V.tens f g) (V.exch b d)
  invol (a b : (Word A T)) : V.comp (V.exch a b) (V.exch b a)=V.idn (a++b)
  unit_left (a : (Word A T)) : reends H rfl (List.append_nil _) (V.exch [] a)=V.idn a
  unit_right (a : (Word A T)) : reends H (List.append_nil _) rfl (V.exch a [])=V.idn a
  hex (a b c : (Word A T)) : V.exch a (b++c) = reends H (List.append_assoc ..) (List.append_assoc .. |>.symm)
    (V.comp (reends H rfl (List.append_assoc ..) (V.tens (V.exch a b) (V.idn c))) (V.tens (V.idn b) (V.exch a c)))
  W0 (a : A) (t:T) : V.wait a (lr t)=V.idn [(a,t)]
  W1 (a:A) {s t u} (h:le s t) (k:le t u) : V.comp (V.wait a h) (V.wait a k)=V.wait a (lt h k)
variable {lr : ∀ t,le t t} {lt : ∀ {s t u},le s t→le t u→le s u}
theorem sound (L : V.Laws lr lt) {a b : (Word A T)} {p q : Term sig le a b}
    (e : Eqn lr lt p q) : V.run p=V.run q := by
  induction e with
  | refl => rfl
  | sym _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | seq _ _ ih jh => simp only [run,ih,jh]
  | par _ _ ih jh => simp only [run,ih,jh]
  | assoc => apply L.assoc
  | left => apply L.left
  | right => apply L.right
  | par_assoc => rw [run_cast]; apply L.par_assoc
  | par_left => apply L.par_left
  | par_right => rw [run_cast]; apply L.par_right
  | par_id => apply L.par_id
  | interchange => apply L.interchange
  | natural => apply L.natural
  | invol => apply L.invol
  | unit_left => rw [run_cast]; apply L.unit_left
  | unit_right => rw [run_cast]; apply L.unit_right
  | hex => simp only [run_cast,run]; apply L.hex
  | W0 => apply L.W0
  | W1 => apply L.W1
end Operations
end MST.Diagrams
