import MST.Population
namespace MST.Schedules
/-- Reordering named event occurrences, without altering labels or boundary wires. -/
inductive Moves {E : Type u} (R : E → E → Prop) : List E → List E → Prop where
  | refl (xs) : Moves R xs xs
  | swap (a b : E) (xs) : ¬R a b → ¬R b a → Moves R (a::b::xs) (b::a::xs)
  | keep (a : E) {xs ys} : Moves R xs ys → Moves R (a::xs) (a::ys)
  | trans {xs ys zs} : Moves R xs ys → Moves R ys zs → Moves R xs zs
variable {E : Type u} {R : E → E → Prop}
def Sorted (xs : List E) := xs.Pairwise (fun a b => ¬ R b a)
private theorem advance (a : E) (xs ys : List E)
    (h : ∀ b ∈ xs, ¬R b a ∧ ¬R a b) : Moves R (xs++a::ys) (a::(xs++ys)) := by
  induction xs with
  | nil => exact .refl _
  | cons b xs ih =>
    obtain ⟨h1,h2⟩ := h b (by simp)
    exact .trans (.keep b (ih (fun z hz => h z (by simp [hz])))) (.swap b a _ h1 h2)
/-- Any two actual linear extensions of the same finite event stock differ
by adjacent transpositions of incomparable occurrences. R may be reachability. -/
theorem linear_extensions {xs ys : List E} (p : xs.Perm ys) (h : Sorted (R:=R) xs)
    (k : Sorted (R:=R) ys) : Moves R xs ys := by
  induction ys generalizing xs with
  | nil => obtain rfl := List.perm_nil.mp p; exact .refl _
  | cons a ys ih =>
    obtain ⟨l,r,rfl⟩ := List.append_of_mem (p.mem_iff.2 (List.mem_cons_self ..))
    have s := List.perm_middle (a:=a) (l₁:=l) (l₂:=r)
    have sp := (List.perm_cons a).1 (s.symm.trans p)
    have L := List.pairwise_append.1 h
    have A := List.pairwise_cons.1 L.2.1
    have B := List.pairwise_cons.1 k
    have H : ∀ b ∈ l, ¬R b a ∧ ¬R a b := by
      intro b hb
      exact ⟨B.1 b (sp.mem_iff.1 (List.mem_append_left _ hb)),
        L.2.2 b hb a (List.mem_cons_self ..)⟩
    have tail : Sorted (R:=R) (l++r) := List.pairwise_append.2
      ⟨L.1,A.2,fun b hb z hz => L.2.2 b hb z (List.mem_cons_of_mem _ hz)⟩
    exact .trans (advance a l r H) (.keep a (ih sp tail B.2))
/-- Typed waiting syntax over any transitive reflexive time relation. -/
structure Time (I : Type u) where
  le : I → I → Prop
  refl : ∀ i, le i i
  trans : ∀ {i j k}, le i j → le j k → le i k
inductive Wait {I : Type u} (T : Time I) : I → I → Type u where
  | id (t) : Wait T t t
  | step {a b} : T.le a b → Wait T a b
  | seq {a b c} : Wait T a b → Wait T b c → Wait T a c
inductive WEqual {I : Type u} {T : Time I} : {a b : I} → Wait T a b → Wait T a b → Prop where
  | refl (p) : WEqual p p
  | symm {p q} : WEqual p q → WEqual q p
  | trans {p q s} : WEqual p q → WEqual q s → WEqual p s
  | ctx {p p' q q'} : WEqual p p' → WEqual q q' → WEqual (.seq p q) (.seq p' q')
  | W0 (t) : WEqual (.step (T.refl t)) (.id t)
  | W1 {a b c} (ab : T.le a b) (bc : T.le b c) :
      WEqual (.seq (.step ab) (.step bc)) (.step (T.trans ab bc))
theorem Wait.proof {I : Type u} {T : Time I} {a b : I} : Wait T a b → T.le a b
  | .id i => T.refl i
  | .step h => h
  | .seq p q => T.trans p.proof q.proof
theorem normalize {I : Type u} {T : Time I} {a b} (p : Wait T a b) : WEqual p (.step p.proof) := by
  induction p with
  | id i => exact .symm (.W0 i)
  | step _ => exact .refl _
  | seq p q hp hq => exact .trans (.ctx hp hq) (.W1 p.proof q.proof)
theorem same_wire {I : Type u} {T : Time I} {a b} (p q : Wait T a b) : WEqual p q :=
  .trans (normalize p) (.symm (normalize q))
end MST.Schedules
