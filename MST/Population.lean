import Std
namespace MST
/-- An equivalence, independent of any external library. -/
structure Iso (A : Type u) (B : Type v) where
  toFun : A → B
  invFun : B → A
  leftInv : ∀ a, invFun (toFun a) = a
  rightInv : ∀ b, toFun (invFun b) = b
/-- Exactly F0--F3, with no representation or comprehension assumed. -/
structure Population (U : Type u) (S : Type v) where
  mem : U → S → Prop
  zero : S
  sing : U → S
  join : S → S → S
  ext : ∀ {s t}, (∀ u, mem u s ↔ mem u t) → s = t
  mem_zero : ∀ u, ¬ mem u zero
  mem_sing : ∀ u v, mem v (sing u) ↔ v = u
  mem_join : ∀ s t u, mem u (join s t) ↔ mem u s ∨ mem u t
namespace Population
variable {U : Type u} {S : Type v} (P : Population U S)
def repr (s : S) : U → Prop := fun x => P.mem x s
def fromList : List U → S
  | [] => P.zero
  | x :: xs => P.join (P.sing x) (fromList xs)
theorem mem_fromList (xs : List U) (u : U) : P.mem u (P.fromList xs) ↔ u ∈ xs := by
  induction xs with
  | nil => simpa [fromList] using P.mem_zero u
  | cons x xs ih => simp [fromList, P.mem_join, P.mem_sing, ih]
/-- A finite capacity witness: a complete list of identity slots, with no
repetition in the size-n specialisation below. -/
noncomputable def representation (us : List U) (all : ∀ x, x ∈ us) :
    Iso S (U → Prop) := by
  classical
  refine ⟨P.repr, fun X => P.fromList (us.filter fun x => decide (X x)), ?_, ?_⟩
  · intro s
    apply P.ext
    intro u
    by_cases h : P.mem u s <;> simp [P.mem_fromList, all, repr, h]
  · intro X
    funext u
    apply propext
    simp [repr, P.mem_fromList, all]
structure Capacity (U : Type u) (n : Nat) where
  slots : List U
  distinct : slots.Nodup
  length : slots.length = n
  complete : ∀ u, u ∈ slots
noncomputable def M1 {n : Nat} (cap : Capacity U n) : Iso S (U → Prop) :=
  P.representation cap.slots cap.complete
theorem repr_zero : P.repr P.zero = fun _ => False := by
  funext u; exact propext ⟨fun h => P.mem_zero u h, False.elim⟩
theorem repr_sing (u : U) : P.repr (P.sing u) = fun x => x = u :=
  funext fun x => propext (P.mem_sing u x)
theorem repr_join (a b : S) : P.repr (P.join a b) = fun x => P.repr a x ∨ P.repr b x :=
  funext fun x => propext (P.mem_join a b x)
def model (U : Type u) : Population U (U → Prop) where
  mem x S := S x
  zero := fun _ => False
  sing x := fun y => y = x
  join S T := fun x => S x ∨ T x
  ext h := funext fun u => propext (h u)
  mem_zero _ := id
  mem_sing _ _ := Iff.rfl
  mem_join _ _ _ := Iff.rfl
end Population
end MST
