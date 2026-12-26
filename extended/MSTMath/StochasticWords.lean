import MSTMath.ControlFactor
import MST.Kan

noncomputable section
namespace MST.Markov
open Matrix
variable {S : Type*} [Fintype S]

def noisy [DecidableEq S] (f : S → S) (ν : Distribution S) (e : ℝ) : Matrix S S ℝ :=
  Matrix.of fun s t => (1-e) * (if f s = t then 1 else 0) + e * ν.val t

theorem noisy_stochastic [DecidableEq S] (f : S → S) (ν : Distribution S) {e : ℝ}
    (lo : 0 ≤ e) (hi : e ≤ 1) : Stochastic (noisy f ν e) := by
  constructor
  · intro s t
    have nonneg : (0 : ℝ) ≤ (if f s = t then 1 else 0) := by split <;> norm_num
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hi) nonneg)
      (mul_nonneg lo (ν.property.1 _))
  · ext s
    have h := ν.property.2
    rw [dotProduct_one] at h
    simp [noisy,mulVec,dotProduct_one,Finset.sum_add_distrib,←Finset.mul_sum,h]

variable {I J : Type*} (P : I → Matrix S S ℝ) (hp : ∀ i, Stochastic (P i)) (o : J → S → ℝ)

abbrev words (I : Type*) : Cat Unit where
  Hom _ _ := List I
  id _ := []
  comp u v := u++v
  id_comp := List.nil_append
  comp_id := List.append_nil
  assoc := List.append_assoc

theorem after_append (x : Distribution S) (u v : List I) :
    after P hp x (u++v) = after P hp (after P hp x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons i u ih => exact ih (step _ (hp i) x)

def dynamics : Act (words I) where
  carrier _ := Distribution S
  map w x := after P hp x w
  map_id _ _ := rfl
  map_comp u v x := after_append P hp x u v

def readout (a : Unit) (j : J) (x : (dynamics P hp).carrier a) : ℝ :=
  (show Distribution S from x).val ⬝ᵥ o j

theorem future_agree (x y : Distribution S) :
    Future.Agree (dynamics P hp) (Lab:=fun _ => J) (Val:=fun _ => ℝ)
      (readout P hp o) () x y ↔ future P hp o x y :=
  ⟨fun h w j => h () w j,fun h _ w j => h w j⟩

variable {D : Type*} [Fintype D] (B : Matrix S D ℝ) (hb : Control.IsColumnBasis P o B)

def transform (z : hull B) : List I → hull B
 | [] => z
 | i::w => transform (coordinateStep P hp o B hb i z) w

theorem transform_append (z : hull B) (u v : List I) :
    transform P hp o B hb z (u++v) =
      transform P hp o B hb (transform P hp o B hb z u) v := by
  induction u generalizing z with
  | nil => rfl
  | cons i u ih => exact ih (coordinateStep P hp o B hb i z)

def reduced : Act (words I) where
  carrier _ := hull B
  map w z := transform P hp o B hb z w
  map_id _ _ := rfl
  map_comp u v z := transform_append P hp o B hb z u v

theorem projected_word (x : Distribution S) (w : List I) :
    project B (after P hp x w) = transform P hp o B hb (project B x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => rw [after,ih,projection_step P hp o B hb,transform]

def projection : NatMap (dynamics P hp) (reduced P hp o B hb) where
  app _ := project B
  natural w x := projected_word P hp o B hb x w

def recover : Iso (Coend.L (reduced P hp o B hb) (Yoneda.y (words I) ())) (hull B) :=
  Coend.repIso (reduced P hp o B hb) ()

theorem recover_word (w : List I)
    (x : Coend.L (reduced P hp o B hb) (Yoneda.y (words I) ())) :
    (recover P hp o B hb).toFun (Coend.map _ _
      (Yoneda.arrow (words I) (a:=()) (b:=()) w) x) =
      transform P hp o B hb ((recover P hp o B hb).toFun x) w :=
  Coend.rep_natural (reduced P hp o B hb) (a:=()) (b:=()) w x
end MST.Markov
end
