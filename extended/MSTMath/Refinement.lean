import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
namespace MST.Refinement
variable {S I O : Type*} (step : I → S → S) (observe : S → O)
def execute (x : S) : List I → S
  | [] => x
  | i::w => execute (step i x) w
def eqv (k : Nat) : Setoid S where
  r x y := ∀ w : List I, w.length ≤ k → observe (execute step x w) = observe (execute step y w)
  iseqv := ⟨fun _ _ _ => rfl,fun h w hw => (h w hw).symm,fun h h' _w hw => (h _ hw).trans (h' _ hw)⟩
theorem refine (k : Nat) (x y : S) :
    (eqv step observe (k+1)).r x y ↔
    (eqv step observe k).r x y ∧ ∀ i, (eqv step observe k).r (step i x) (step i y) := by
  constructor
  · intro h
    exact ⟨fun w hw => h w (by omega),fun i w hw => h (i::w) (by simp; omega)⟩
  · rintro ⟨h,hh⟩ (_|⟨i,w⟩) hw
    · exact h [] (Nat.zero_le _)
    · exact hh i w (by simpa using hw)
theorem zero (x y : S) : (eqv step observe 0).r x y ↔ observe x = observe y := by
  refine ⟨fun h => h [] (by simp),?_⟩
  intro h w hw; have : w=[] := List.length_eq_zero_iff.mp (by omega)
  subst w; exact h
def forget (k : Nat) : Quotient (eqv step observe (k+1)) → Quotient (eqv step observe k) :=
  Quotient.map id fun x y h => ((refine step observe k x y).mp h).1
theorem onto (k : Nat) : Function.Surjective (forget step observe k) := by
  intro x; induction x using Quotient.inductionOn with | _ x => exact ⟨⟦x⟧,rfl⟩
noncomputable def blockCount (k : Nat) := Nat.card (Quotient (eqv step observe k))
theorem strict_raises [Finite S] {k : Nat}
    (h : eqv step observe k ≠ eqv step observe (k+1)) :
    blockCount step observe k < blockCount step observe (k+1) := by
  classical
  letI := Fintype.ofFinite S
  have non : ¬Function.Injective (forget step observe k) := by
    intro hi; apply h; ext x y
    refine ⟨fun h => Quotient.exact (@hi ⟦x⟧ ⟦y⟧ (Quotient.sound h)),?_⟩
    exact fun h => ((refine step observe k x y).mp h).1
  simpa only [blockCount,Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_surjective_not_injective _ (onto step observe k) non
theorem constant_tail {k} (h : eqv step observe k = eqv step observe (k+1)) :
    ∀ m, eqv step observe (k+m) = eqv step observe k := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    ext x y
    change (eqv step observe ((k+m)+1)).r x y ↔ (eqv step observe k).r x y
    rw [refine,ih,←refine,h.symm]
theorem bound [Finite S] (k : Nat) : blockCount step observe k ≤ Nat.card S :=
  Nat.card_le_card_of_surjective _ Quotient.mk_surjective
theorem stable [Finite S] :
    let b := Nat.card S - blockCount step observe 0
    eqv step observe b = eqv step observe (b+1) := by
  let P := eqv step observe
  let c := blockCount step observe
  let b := Nat.card S - c 0
  change P b = P (b+1)
  by_contra ne
  have h : ∀ k ≤ b, c k < c (k+1) := by
    intro k hk; apply strict_raises step observe
    intro same; apply ne
    have h1 := constant_tail step observe same (b-k)
    have h2 := constant_tail step observe same (b+1-k)
    rw [show k+(b-k)=b by omega] at h1
    rw [show k+(b+1-k)=b+1 by omega] at h2
    exact h1.trans h2.symm
  have hh : ∀ k ≤ b+1, c 0 + k ≤ c k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro hk; have := h k (by omega); have := ih (by omega); omega
  have he := hh (b+1) le_rfl
  have h0 : c 0 ≤ Nat.card S := bound step observe 0
  have hb : c (b+1) ≤ Nat.card S := bound step observe _
  dsimp [b] at he hb; omega
theorem O8 [Finite S] (x y : S) :
    (eqv step observe (Nat.card S - blockCount step observe 0)).r x y ↔
    ∀ w, observe (execute step x w) = observe (execute step y w) := by
  refine ⟨fun h w => ?_,fun h w _ => h w⟩
  let b := Nat.card S - blockCount step observe 0
  have hr := constant_tail step observe (k:=b) (stable step observe) w.length
  have hw : (eqv step observe (b+w.length)).r x y := hr ▸ h
  exact hw w (by omega)

end MST.Refinement
