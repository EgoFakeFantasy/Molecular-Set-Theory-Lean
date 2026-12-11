import MST.Box
noncomputable section
namespace MST.Diagrams.Free
universe u v
set_option autoImplicit false
variable {A R T : Type u} {S : Ports.Signature A R} {le : T → T → Prop}
variable {lr : ∀ t,le t t} {lt : ∀ {s t u},le s t→le t u→le s u}

local notation "B" => Box S lr lt
local notation "H" => Hom S lr lt
local notation "O" => ops S lr lt
local notation "L" => laws S lr lt
local notation "𝟙" => Box.one (S:=S) (lr:=lr) (lt:=lt)
local notation "χ" => Box.swap (S:=S) (lr:=lr) (lt:=lt)
local infixr:55 " ≫ " => Box.seq
local infixr:65 " ⊗ " => Box.par

namespace Box
theorem right_then_left (f g:B) :
    ((f ⊗ 𝟙 g.src) ≫ (𝟙 f.dst ⊗ g)) = (f ⊗ g) := by
  rw [interchange (f:=f) (g:=𝟙 f.dst) (h:=𝟙 g.src) (k:=g) rfl rfl, right rfl, left rfl]
theorem left_then_right (f g:B) :
    ((𝟙 f.src ⊗ g) ≫ (f ⊗ 𝟙 g.dst)) = (f ⊗ g) := by
  rw [interchange (f:=𝟙 f.src) (g:=f) (h:=g) (k:=𝟙 g.dst) rfl rfl, left rfl, right rfl]
theorem hex_left (a b c:Word A T) :
    χ (a++b) c = ((𝟙 a ⊗ χ b c) ≫ (χ a c ⊗ 𝟙 b)) := by
  let f := χ c a ⊗ 𝟙 b
  let g := 𝟙 a ⊗ χ c b
  let h := 𝟙 a ⊗ χ b c
  let j := χ a c ⊗ 𝟙 b
  have gh : (g ≫ h)=𝟙 g.src := by
    unfold g h
    rw [interchange (f:=𝟙 a) (g:=𝟙 a) (h:=χ c b) (k:=χ b c) rfl rfl,
      left (f:=𝟙 a) (a:=a) rfl, invol, par_one]; rfl
  have fj : (f ≫ j)=𝟙 f.src := by
    unfold f j
    rw [interchange (f:=χ c a) (g:=χ a c) (h:=𝟙 b) (k:=𝟙 b) rfl rfl,
      left (f:=𝟙 b) (a:=b) rfl, invol, par_one]; rfl
  have fg : f.dst=g.src := List.append_assoc ..
  have hj : h.dst=j.src := (List.append_assoc ..).symm
  have canc : (χ c (a++b) ≫ (h ≫ j)) = 𝟙 (c++(a++b)) := by
    rw [hex,assoc (f:=f) (g:=g) fg (by rw [src_seq hj]; rfl),
      ←assoc (f:=g) (g:=h) rfl hj,gh,left (by simp [g,j]),fj]; simp [f]
  have h' : (χ c (a++b)).dst=(h ≫ j).src := by rw [src_seq hj]; simp [h]
  have v := assoc (f:=χ (a++b) c) (g:=χ c (a++b)) rfl h'
  rw [invol,left (a:=(a++b)++c) (f:=h≫j) h',canc,right (f:=χ (a++b) c) (a:=c++(a++b)) rfl] at v
  exact v.symm
end Box

namespace Route
variable {X : Type v} (d : X → A×T)
local notation "V" => walk (S:=S) (lr:=lr) (lt:=lt) d
/-- A particular arrow is represented by an adjacent route on named ports. -/
def Routes (x y : List X) (f:B) := ∃ w:Walk x y, f=Box.wrap (V w)
variable {d} {x y z r t : List X} {f g : Box S lr lt}
namespace Routes
theorem ends (v:Routes d x y f) : f.src=x.map d ∧ f.dst=y.map d := by
  obtain ⟨_,rfl⟩ := v; exact ⟨rfl,rfl⟩
theorem perm (v:Routes d x y f) : x.Perm y := by obtain ⟨w,_⟩ := v; exact w.permutation
theorem unique (p:Routes d x y f) (q:Routes d x y g) (h:x.Nodup) : f=g := by
  obtain ⟨w,rfl⟩ := p; obtain ⟨u,rfl⟩ := q; exact congrArg Box.wrap (route_coherence d h w u)
theorem seq (p:Routes d x y f) (q:Routes d y z g) : Routes d x z (f≫g) := by
  obtain ⟨w,rfl⟩ := p; obtain ⟨u,rfl⟩ := q; exact ⟨Walk.joins w u,Box.of_seq (V w) (V u)⟩
theorem par (p:Routes d x y f) (q:Routes d r t g) : Routes d (x++r) (y++t) (f⊗g) := by
  obtain ⟨w,rfl⟩ := p; obtain ⟨u,rfl⟩ := q
  exact ⟨alongside w u,(Box.wrap_heq (List.map_append ..) (List.map_append ..) (walk_tensor (S:=S) (lr:=lr) (lt:=lt) d w u)).symm⟩
variable (d)
theorem refl (x:List X) : Routes d x x (𝟙 (x.map d)) := ⟨.idn x,rfl⟩
theorem exists_of_perm (h:x.Perm y) : ∃ f:B, Routes d x y f := by
  have t : Nonempty (Walk x y) := by
    induction h with
    | nil => exact ⟨.idn []⟩
    | cons a _ ih => exact ⟨under a (Classical.choice ih)⟩
    | swap a b r => exact ⟨.hop (.flip b a r)⟩
    | trans _ _ ih jh => exact ⟨.joins (Classical.choice ih) (Classical.choice jh)⟩
  exact ⟨_,(Classical.choice t),rfl⟩
theorem single (a b:X) : Routes d [a,b] [b,a] (χ [d a] [d b]) := by
  refine ⟨.hop (.flip a b []),?_⟩
  change χ [d a] [d b] = (χ [d a] [d b] ⊗ 𝟙 [])
  rw [Box.par_right]
theorem block_one (a:X) (y:List X) : Routes d (a::y) (y++[a]) (χ [d a] (y.map d)) := by
  induction y with
  | nil => simp; exact refl d [a]
  | cons b r ih =>
    have p := (single (S:=S) (lr:=lr) (lt:=lt) d a b).par (refl d r)
    have q := (refl (S:=S) (lr:=lr) (lt:=lt) d [b]).par ih
    change Routes d _ _ (χ [d a] ([d b]++r.map d))
    rw [Box.hex]; exact p.seq q
/-- Every primitive block exchange has the actual adjacent decomposition;
no use is made of distinctness of the object labels. -/
theorem block (x y:List X) : Routes d (x++y) (y++x) (χ (x.map d) (y.map d)) := by
  induction x with
  | nil => simp; exact refl d y
  | cons a r ih =>
    have p := (refl (S:=S) (lr:=lr) (lt:=lt) d [a]).par ih
    have q := (block_one (S:=S) (lr:=lr) (lt:=lt) d a y).par (refl d r)
    rw [List.append_assoc] at q
    change Routes d _ _ (χ ([d a]++r.map d) (y.map d))
    rw [Box.hex_left]; exact p.seq q
end Routes
end Route
end MST.Diagrams.Free
