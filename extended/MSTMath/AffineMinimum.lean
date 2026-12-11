import MSTMath.ControlDimension
noncomputable section
namespace MST.Markov
open Matrix Module Submodule
variable {S D : Type*} [Fintype S] [Fintype D]

/-- Every mass-zero vector is a common positive multiple of the
difference of two genuine probability vectors. -/
theorem scaled_difference [Nonempty S] (x : S → ℝ) (h : ∑ s, x s = 0) :
    ∃ (c : ℝ) (u v : Distribution S), 0 < c ∧ x = c • (u.val-v.val) := by
  let y := fun s => |x s|+1
  let c := ∑ s, y s
  have pos (s) : 0 < y s := by dsimp [y]; positivity
  have hc : 0 < c := Finset.sum_pos (fun s _ => pos s) Finset.univ_nonempty
  let u : Distribution S := ⟨c⁻¹ • (x+y),by
    constructor
    · intro s
      apply mul_nonneg (inv_nonneg.2 hc.le)
      change 0 ≤ x s + (|x s|+1)
      linarith [neg_le_abs (x s)]
    · rw [smul_dotProduct,smul_eq_mul,dotProduct_one]
      simp only [Pi.add_apply,Finset.sum_add_distrib,h,zero_add]
      exact inv_mul_cancel₀ hc.ne'⟩
  let v : Distribution S := ⟨c⁻¹ • y,by
    constructor
    · intro s; exact mul_nonneg (inv_nonneg.2 hc.le) (pos s).le
    · rw [smul_dotProduct,smul_eq_mul,dotProduct_one]; exact inv_mul_cancel₀ hc.ne'⟩
  refine ⟨c,u,v,hc,?_⟩
  change x = c • (c⁻¹ • (x+y) - c⁻¹ • y)
  rw [←smul_sub,add_sub_cancel_right,smul_smul,mul_inv_cancel₀ hc.ne',one_smul]

def atom [DecidableEq S] (s : S) : Distribution S :=
  ⟨Pi.single s 1,fun t => by by_cases e : t=s <;> simp [e],
    by simp [dotProduct_one,Pi.single_apply]⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (G : Set E) (p : Distribution S → G)

/-- On the finite simplex an affine map is determined by point masses.
The next theorem below needs just this one type of barycentric identity. -/
def Barycentric [DecidableEq S] : Prop :=
  ∀ u : Distribution S, (p u).val = ∑ s, u.val s • (p (atom s)).val

/-- Binary convex affinity, with no assumed extension to the ambient
vector space. Writing weights homogeneously also permits both to vanish. -/
def PreservesPairs : Prop :=
  ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ x y u : Distribution S,
    a • x.val + b • y.val = (a+b) • u.val →
    a • (p x).val + b • (p y).val = (a+b) • (p u).val

theorem finite_pairs (h : PreservesPairs G p) {K : Type*} (X : K → Distribution S)
    (w : K → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset K) (u : Distribution S)
    (avg : ∑ i ∈ s, w i • (X i).val = (∑ i ∈ s, w i) • u.val) :
    ∑ i ∈ s, w i • (p (X i)).val = (∑ i ∈ s,w i) • (p u).val := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => simp
  | @insert i s hi ih =>
    let t := ∑ j ∈ s,w j
    let v := ∑ j ∈ s,w j • (X j).val
    have ht : 0 ≤ t := Finset.sum_nonneg fun j _ => hw j
    have ex : ∃ y : Distribution S, v = t • y.val := by
      by_cases z : t = 0
      · have hw0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).1 z
        refine ⟨u,?_⟩
        rw [z,zero_smul]
        exact Finset.sum_eq_zero fun j hj => by rw [hw0 j hj,zero_smul]
      · have mass : v ⬝ᵥ 1 = t := by
          dsimp [v]
          rw [sum_dotProduct]
          simp only [smul_dotProduct,smul_eq_mul,show ∀ j,(X j).val ⬝ᵥ 1 = 1 from
            fun j => (X j).property.2,mul_one,t]
        refine ⟨⟨t⁻¹ • v,?_,?_⟩,?_⟩
        · intro a
          apply mul_nonneg (inv_nonneg.2 ht)
          dsimp [v]; rw [Finset.sum_apply]
          exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) ((X j).property.1 a)
        · rw [smul_dotProduct,smul_eq_mul,mass,inv_mul_cancel₀ z]
        · change v = t • (t⁻¹ • v)
          rw [smul_smul,mul_inv_cancel₀ z,one_smul]
    obtain ⟨y,hy⟩ := ex
    rw [Finset.sum_insert hi,Finset.sum_insert hi,ih y hy]
    rw [Finset.sum_insert hi,Finset.sum_insert hi] at avg
    exact h _ _ (hw i) ht (X i) y u (by rw [←hy]; exact avg)

theorem finite_mixtures (h : PreservesPairs G p) {K : Type*} [Fintype K]
    (X : K → Distribution S) (w : Distribution K) (u : Distribution S)
    (avg : u.val = ∑ i, w.val i • (X i).val) :
    (p u).val = ∑ i, w.val i • (p (X i)).val := by
  have mass := w.property.2
  rw [dotProduct_one] at mass
  have e := finite_pairs G p h X w.val w.property.1 Finset.univ u (by rw [mass,one_smul,avg])
  rw [mass,one_smul] at e
  exact e.symm

theorem by_atoms [DecidableEq S] (h : PreservesPairs G p) : Barycentric G p := by
  intro u
  apply finite_mixtures G p h atom u u
  ext j
  simp [atom,Finset.sum_apply,Pi.single_apply]

variable (B : Matrix S D ℝ)
omit [Fintype D] in
theorem lifted_affine {K : Type*} [Fintype K] (gp : Function.Surjective p)
    (h : G → hull B) (factor : ∀ x, h (p x) = project B x)
    (pres : ∀ (a : K → Distribution S) (w : Distribution K) (u : Distribution S),
      u.val = ∑ i, w.val i • (a i).val →
       (p u).val = ∑ i, w.val i • (p (a i)).val)
    (a : K → G) (w : Distribution K) (u : G)
    (avg : u.val = ∑ i, w.val i • (a i).val) :
    (h u).val = ∑ i, w.val i • (h (a i)).val := by
  let f (i : K) := (gp (a i)).choose
  have hf (i) : p (f i) = a i := (gp (a i)).choose_spec
  let x : Distribution S := ⟨∑ i, w.val i • (f i).val, by
    constructor
    · intro s
      rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (w.property.1 i) ((f i).property.1 s)
    · rw [sum_dotProduct]
      simpa only [smul_dotProduct,smul_eq_mul,show ∀ i,(f i).val ⬝ᵥ 1 = 1 from
        fun i => (f i).property.2,mul_one] using (by simpa [dotProduct_one] using w.property.2 :
          ∑ i, w.val i = 1)⟩
  have hxu : p x = u := Subtype.ext (by rw [pres f w x rfl,avg]; simp only [hf])
  rw [←hxu,factor]
  change B.vecMulLinear (∑ i, w.val i • (f i).val) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,←hf,factor]
  rfl

/-- P4 minimality among affine quotients. No injectivity of a nonlinear
code and no preexisting affine extension of the quotient map is assumed. -/
theorem affine_minimal [FiniteDimensional ℝ E] [Nonempty S] [DecidableEq S]
    (aff : Barycentric G p) (ind : LinearIndependent ℝ B.col)
    (kernel : ∀ x y, p x = p y → project B x = project B y) :
    Fintype.card D - 1 ≤ finrank ℝ (affineSpan ℝ G).direction := by
  let U := (affineSpan ℝ G).direction
  let s₀ := Classical.arbitrary S
  let z := (p (atom s₀)).val
  let w : S → U := fun s =>
    ⟨(p (atom s)).val-z, AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ G (p (atom s)).property)
      (subset_affineSpan ℝ G (p (atom s₀)).property)⟩
  let L := Fintype.linearCombination ℝ w
  let M := Fintype.linearCombination ℝ (fun _ : S => (1:ℝ))
  let A := L.prod M
  have wsum (u : Distribution S) : (L u.val).val = (p u).val-z := by
    have mass := u.property.2
    rw [dotProduct_one] at mass
    simp only [L,Fintype.linearCombination_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      w,smul_sub,Finset.sum_sub_distrib,←aff u,←Finset.sum_smul,mass,one_smul]
  have incl : LinearMap.ker A ≤ LinearMap.ker B.vecMulLinear := by
    intro x hx
    have k : L x = 0 := congrArg Prod.fst (show A x = 0 from hx)
    have m : M x = 0 := congrArg Prod.snd (show A x = 0 from hx)
    have mass : ∑ s, x s = 0 := by simpa [M,Fintype.linearCombination_apply] using m
    obtain ⟨c,u,v,hc,rfl⟩ := scaled_difference x mass
    rw [map_smul,map_sub,smul_eq_zero,or_iff_right hc.ne',sub_eq_zero] at k
    have same : p u = p v := Subtype.ext (sub_left_inj.mp (by rw [←wsum,←wsum,k] :
      (p u).val-z = (p v).val-z))
    have zp : B.vecMulLinear u.val = B.vecMulLinear v.val :=
      congrArg Subtype.val (kernel u v same)
    rw [LinearMap.mem_ker,map_smul,map_sub,zp,sub_self,smul_zero]
  have rank := LinearMap.finrank_range_add_finrank_ker A
  have other := LinearMap.finrank_range_add_finrank_ker B.vecMulLinear
  have on : LinearMap.range B.vecMulLinear = ⊤ := LinearMap.range_eq_top.2 (row_onto B ind)
  rw [on,finrank_top,finrank_pi] at other
  have hle := (LinearMap.range A).finrank_le
  rw [Module.finrank_prod,Module.finrank_self] at hle
  have ker := Submodule.finrank_mono incl
  change Fintype.card D - 1 ≤ finrank ℝ U
  omega
/-- Affine P4, including the dimension inequality for the actual image,
not the surrounding coordinate space. -/
theorem P4_affine {I J : Type*} [FiniteDimensional ℝ E] [Nonempty S]
    (P : I → Matrix S S ℝ) (hp : ∀ i, Stochastic (P i)) (o : J → S → ℝ)
    (hb : Control.IsColumnBasis P o B) (i₀ : D) (one : B.col i₀ = 1)
    (gp : Function.Surjective p) (aff : PreservesPairs G p)
    (act : I → G → G) (rd : J → G → ℝ)
    (trans : ∀ i x, p (step (P i) (hp i) x) = act i (p x))
    (read : ∀ j x, x.val ⬝ᵥ o j = rd j (p x)) :
    finrank ℝ (affineSpan ℝ (hull B)).direction ≤ finrank ℝ (affineSpan ℝ G).direction ∧
    ∃ h : G → hull B, Function.Surjective h ∧ (∀ x, h (p x) = project B x) ∧
      (∀ i y, h (act i y) = coordinateStep P hp o B hb i (h y)) ∧
      (∀ j y, coordinateRead P o B hb j (h y) = rd j y) ∧
      ∀ (n : ℕ) (a : Fin n → G) (w : Distribution (Fin n)) (u : G),
        u.val = ∑ i, w.val i • (a i).val → (h u).val = ∑ i, w.val i • (h (a i)).val := by
  classical
  obtain ⟨h,⟨sur,factor,tr,r⟩,_⟩ := P4 P hp o B hb p gp act rd trans read
  refine ⟨?_,h,sur,factor,tr,r,fun n => lifted_affine G p B gp h factor (finite_mixtures G p aff)⟩
  rw [affine_dimension B hb.1 i₀ one]
  exact affine_minimal G p B (by_atoms G p aff) hb.1 (fun x y e => by rw [←factor,←factor,e])

end MST.Markov
end
