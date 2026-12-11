import Std
namespace MST.IdentityChains
universe u v
variable {S : Type u}

/-- A finite-line predecessor system. The rank is obtained from event order when
we apply this definition to ports. Distinct nodes cannot share a predecessor. -/
structure Lines (S : Type u) where
  parent : S → Option S
  level : S → Nat
  smaller : ∀ {x y}, parent x = some y → level y < level x
  noCopy : ∀ {x y z}, parent x = some z → parent y = some z → x = y

namespace Lines
variable (L : Lines S)
def code (s : S) : S × Nat :=
  match h : L.parent s with
  | none => (s,0)
  | some t => let c := code t; (c.1,c.2+1)
termination_by L.level s
decreasing_by exact L.smaller h

theorem code_none {s} (h : L.parent s = none) : L.code s = (s,0) := by
  rw [code]; split <;> simp_all
theorem code_some {s t} (h : L.parent s = some t) :
    L.code s = ((L.code t).1,(L.code t).2+1) := by rw [code]; split <;> simp_all

theorem origin_is_root (s : S) : L.parent (L.code s).1 = none := by
  cases hs : L.parent s with
  | none => rw [L.code_none hs]; exact hs
  | some t => rw [L.code_some hs]; exact origin_is_root t
termination_by L.level s
decreasing_by exact L.smaller hs

/-- Proper ancestry follows the real continuation edges only. -/
inductive Before (L : Lines S) (s : S) : S → Prop where
  | first {t} : L.parent t = some s → Before L s t
  | later {u t} : Before L s u → L.parent t = some u → Before L s t

theorem before_level {s t : S} (h : L.Before s t) : L.level s < L.level t := by
  induction h with
  | first e => exact L.smaller e
  | later _ e ih => exact Nat.lt_trans ih (L.smaller e)

theorem compare_depth {s t : S} (h : (L.code s).1 = (L.code t).1)
    (d : (L.code s).2 ≤ (L.code t).2) : s = t ∨ L.Before s t := by
  cases et : L.parent t with
  | none =>
    rw [L.code_none et] at h d
    cases es : L.parent s with
    | none => rw [L.code_none es] at h; exact Or.inl h
    | some p => rw [L.code_some es] at d; simp at d
  | some v =>
    rw [L.code_some et] at h d
    by_cases le : (L.code s).2 ≤ (L.code v).2
    · rcases compare_depth (s:=s) (t:=v) h le with hs|hs
      · subst s; exact .inr (.first et)
      · exact .inr (.later hs et)
    · cases es : L.parent s with
      | none => rw [L.code_none es] at le; simp at le
      | some u =>
        rw [L.code_some es] at h d
        have du : (L.code u).2 ≤ (L.code v).2 := Nat.le_of_succ_le_succ d
        have eqDepth : (L.code u).2 = (L.code v).2 := by rw [L.code_some es] at le; simp at le; omega
        rcases compare_depth (s:=u) (t:=v) h du with ee|aa
        · subst u; exact .inl (L.noCopy es et)
        · have inc {a b : S} (hb : L.Before a b) : (L.code a).2 < (L.code b).2 := by
            induction hb with
            | first e => rw [L.code_some e]; simp
            | later _ e ih => rw [L.code_some e]; simp; omega
          exact False.elim (Nat.ne_of_lt (inc aa) eqDepth)
termination_by L.level t
decreasing_by all_goals exact L.smaller et

theorem same_origin {s t : S} (h : (L.code s).1 = (L.code t).1) :
    s=t ∨ L.Before s t ∨ L.Before t s := by
  rcases Nat.le_total (L.code s).2 (L.code t).2 with h1|h2
  · rcases L.compare_depth h h1 with e|e; exact .inl e; exact .inr (.inl e)
  · rcases L.compare_depth h.symm h2 with e|e; exact .inl e.symm; exact .inr (.inr e)

theorem constant_root {A : Type v} (a : S → A) (pres : ∀ {s t}, L.parent s = some t → a s = a t)
    (s : S) : a s = a (L.code s).1 := by
  cases e : L.parent s with
  | none => rw [L.code_none e]
  | some t => rw [L.code_some e]; exact (pres e).trans (constant_root a pres t)
termination_by L.level s
decreasing_by exact L.smaller e

/-- At a cut there is at most one live occurrence with each global origin. -/
theorem no_duplicate_at_cut (stop : S → Nat)
    (edge : ∀ {s t}, L.parent t = some s → stop s ≤ L.level t)
    {a b : S} {j : Nat} (ha : L.level a ≤ j ∧ j < stop a) (hb : L.level b ≤ j ∧ j < stop b)
    (eq : (L.code a).1 = (L.code b).1) : a=b := by
  have disj {x y} (h : L.Before x y) : stop x ≤ L.level y := by
    induction h with
    | first e => exact edge e
    | later _ e ih => exact Nat.le_trans ih (Nat.le_of_lt (L.smaller e))
  rcases L.same_origin eq with h|h|h
  · exact h
  · have := disj h; omega
  · have := disj h; omega

end Lines
end MST.IdentityChains

