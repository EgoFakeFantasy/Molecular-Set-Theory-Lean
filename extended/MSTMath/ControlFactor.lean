import MSTMath.RationalControl
noncomputable section
namespace MST.Markov
open Matrix Module Submodule
variable {S D I J : Type*} [Fintype S] [Fintype D]
variable (P : I → Matrix S S ℝ) (hp : ∀ i, Stochastic (P i)) (o : J → S → ℝ)
variable (B : Matrix S D ℝ) (hb : Control.IsColumnBasis P o B)
def project (x : Distribution S) : hull B := ⟨x.val ᵥ* B,x,rfl⟩
omit [Fintype D] in
theorem project_surjective : Function.Surjective (project B) := by
  rintro ⟨z,x,h⟩; exact ⟨x,Subtype.ext h⟩

omit [Fintype D] in
include hb in
theorem P3_class (x y : Distribution S) :
    project B x = project B y ↔ future P hp o x y := by
  rw [P2_annihilator]
  constructor
  · intro eqn
    have e := congrArg Subtype.val eqn
    have zero (i : D) : (x.val-y.val) ⬝ᵥ B.col i = 0 := by
      rw [sub_dotProduct]; exact sub_eq_zero.2 (congrFun e i)
    have sub : span ℝ (Set.range B.col) ≤ LinearMap.ker (dotProductBilin ℝ ℝ (x.val-y.val)) := by
      apply span_le.2; rintro _ ⟨i,rfl⟩; exact zero i
    rw [hb.2] at sub; exact fun _ w => sub w
  · intro h; apply Subtype.ext; funext i
    have z := h (B.col i) (by rw [←hb.2]; exact subset_span (Set.mem_range_self i))
    exact sub_eq_zero.1 ((sub_dotProduct x.val y.val _).symm ▸ z)

def coordinateStep (i : I) (z : hull B) : hull B :=
  let existsM := Control.P7 P o B (fun k => (hp k).2) hb i
  ⟨z.val ᵥ* existsM.choose,hull_update B _ (hp i) _ existsM.choose_spec.1 z.property⟩
theorem projection_step (i : I) (x : Distribution S) :
    project B (step (P i) (hp i) x) = coordinateStep P hp o B hb i (project B x) := by
  apply Subtype.ext
  let M := Control.P7 P o B (fun k => (hp k).2) hb i
  exact (vecMul_vecMul _ _ _).trans ((congrArg (fun N => x.val ᵥ* N) M.choose_spec.1).trans (vecMul_vecMul _ _ _).symm)

def coordinateRead (j : J) (z : hull B) := z.val ⬝ᵥ (Control.read_coordinates P o B hb j).choose
theorem projection_read (j : J) (x : Distribution S) :
    x.val ⬝ᵥ o j = coordinateRead P o B hb j (project B x) := by
  let C := Control.read_coordinates P o B hb j
  change x.val ⬝ᵥ o j = (x.val ᵥ* B) ⬝ᵥ C.choose
  rw [←dotProduct_mulVec,C.choose_spec.1]

/-- The state space is the actual convex hull. The factor commutes with every
control and recovers every current readout, not just an unspecified quotient. -/
theorem P4 {G : Type*} (p : Distribution S → G) (gp : Function.Surjective p)
    (act : I → G → G) (rd : J → G → ℝ)
    (trans : ∀ i x, p (step (P i) (hp i) x) = act i (p x))
    (read : ∀ j x, x.val ⬝ᵥ o j = rd j (p x)) :
    ∃! h : G → hull B, Function.Surjective h ∧ (∀ x, h (p x) = project B x) ∧
      (∀ i y, h (act i y) = coordinateStep P hp o B hb i (h y)) ∧
      ∀ j y, coordinateRead P o B hb j (h y) = rd j y := by
  let h := fun y => project B (gp y).choose
  have ker {x y : Distribution S} (e : p x=p y) : future P hp o x y := by
    apply greatest P hp o (fun x y => p x=p y) _ _ e
    · intro x y h j; rw [read,read,h]
    · intro x y h i; rw [trans,trans,h]
  have factors (x) : h (p x)=project B x := (P3_class P hp o B hb _ _).2 (ker (gp (p x)).choose_spec)
  refine ⟨h,⟨?_,factors,?_,?_⟩,?_⟩
  · intro z; obtain ⟨x,rfl⟩ := project_surjective B z; exact ⟨_,factors x⟩
  · intro i y; obtain ⟨x,rfl⟩ := gp y
    rw [←trans,factors,factors,projection_step P hp o B hb]
  · intro j y; obtain ⟨x,rfl⟩ := gp y
    rw [factors,←projection_read,read]
  · intro k hk; funext y; obtain ⟨x,rfl⟩ := gp y
    exact (hk.2.1 x).trans (factors x).symm
end MST.Markov
