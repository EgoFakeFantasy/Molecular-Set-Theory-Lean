import MSTMath.VectorHomology

namespace MST.Persistence
open MST.Graded MST.Chains
noncomputable section
variable {X Y X' Y' X'' Y'' G L : Type*} [Preorder L] [DecidableEq X] [DecidableEq X'] [DecidableEq X'']
variable {R : Rel X Y L} {S : Rel X' Y' L} {T : Rel X'' Y'' L}

def object (R : Rel X Y L) (k : ℕ) (t : L) := vectorH (face R t) k

def restrict (R : Rel X Y L) (k : ℕ) {t s : L} (h : s ≤ t) :
    vectorH (face R t) k →ₗ[F2] vectorH (face R s) k :=
  onH _ _ id (fun σ hσ => by simpa using threshold h hσ) k

def component (f : Hom R S) (k : ℕ) (t : L) : vectorH (face R t) k →ₗ[F2] vectorH (face S t) k :=
  onH _ _ f.left (fun _ => map_face f) k

theorem L9_id (R : Rel X Y L) (k : ℕ) (t : L) : restrict R k (le_refl t) = LinearMap.id :=
  onH_id _ _
theorem L9_comp (R : Rel X Y L) (k : ℕ) {r s t : L} (h : r ≤ s) (j : s ≤ t) :
    restrict R k (h.trans j) = (restrict R k h).comp (restrict R k j) :=
  onH_comp _ _ _ id id _ _ _

theorem component_id (R : Rel X Y L) (k : ℕ) (t : L) : component (homId R) k t = LinearMap.id :=
  onH_id _ _
theorem component_comp (f : Hom R S) (g : Hom S T) (k : ℕ) (t : L) :
    component (homComp f g) k t = (component g k t).comp (component f k t) :=
  onH_comp _ _ _ f.left g.left _ _ _

theorem naturality (f : Hom R S) (k : ℕ) {s t : L} (h : s ≤ t) :
    (restrict S k h).comp (component f k t) = (component f k s).comp (restrict R k h) := by
  unfold restrict component
  rw [← onH_comp,← onH_comp]; rfl

variable [Group G] [MulAction G X] [MulAction G Y]

def symmetry (R : Rel X Y L) (pres : ∀ (g : G) x y, R (g • x) (g • y) = R x y) (g : G) : Hom R R :=
  ⟨(g • ·),(g • ·),fun x y => (pres g x y).ge⟩
omit [DecidableEq X] in
theorem sym_one (R : Rel X Y L) (pres : ∀ (g : G) x y, R (g • x) (g • y) = R x y) :
    symmetry R pres 1 = homId R := by
  unfold symmetry homId; simp only [one_smul]; rfl
omit [DecidableEq X] in
theorem sym_mul (R : Rel X Y L) (pres : ∀ (g : G) x y, R (g • x) (g • y) = R x y) (g h : G) :
    symmetry R pres (g*h) = homComp (symmetry R pres h) (symmetry R pres g) := by
  unfold symmetry homComp
  simp only [mul_smul]; rfl

def action (R : Rel X Y L) (pres : ∀ (g : G) x y, R (g • x) (g • y) = R x y) (k : ℕ) (t : L) :
    G →* Module.End F2 (vectorH (face R t) k) where
  toFun g := component (symmetry R pres g) k t
  map_one' := by rw [sym_one,component_id]; rfl
  map_mul' g h := by rw [sym_mul,component_comp]; rfl

theorem L8_inverse (R : Rel X Y L) (pres : ∀ (g : G) x y, R (g • x) (g • y) = R x y) (k : ℕ) (t : L) (g : G) :
    action R pres k t g⁻¹ * action R pres k t g = 1 ∧ action R pres k t g * action R pres k t g⁻¹ = 1 := by
  constructor <;> rw [← map_mul] <;> simp
theorem L9_equivariant (R : Rel X Y L) (pres : ∀ (g : G) x y, R (g • x) (g • y) = R x y) (k : ℕ) {s t : L} (h : s ≤ t) (g : G) :
    (restrict R k h).comp (action R pres k t g) = (action R pres k s g).comp (restrict R k h) :=
  naturality _ _ _

end
end MST.Persistence

