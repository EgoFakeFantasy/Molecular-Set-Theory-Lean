import MST.Population
namespace MST
/-- A small category, with arrows composed in execution order. -/
structure Cat (Obj : Type u) where
  Hom : Obj → Obj → Type v
  id : (a : Obj) → Hom a a
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)
structure Act {Obj : Type u} (C : Cat Obj) where
  carrier : Obj → Type w
  map : ∀ {a b}, C.Hom a b → carrier a → carrier b
  map_id : ∀ a x, map (C.id a) x = x
  map_comp : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c) x,
    map (C.comp f g) x = map g (map f x)
structure NatMap {Obj : Type u} {C : Cat Obj} (F : Act C) (G : Act C) where
  app : ∀ a, F.carrier a → G.carrier a
  natural : ∀ {a b} (f : C.Hom a b) x, app b (F.map f x) = G.map f (app a x)
theorem NatMap.ext {O : Type u} {C : Cat O} {F G : Act C} {t v : NatMap F G} (e : t.app = v.app) : t = v := by
  cases t; cases v; cases e; rfl
namespace Future
variable {Obj : Type u} {C : Cat Obj} (F : Act C)
variable {Lab : Obj → Type l} {Val : {a : Obj} → Lab a → Type z}
variable (o : (a : Obj) → (j : Lab a) → F.carrier a → Val j)
def Agree (a : Obj) (x y : F.carrier a) :=
  ∀ (b : Obj) (f : C.Hom a b) (j : Lab b), o b j (F.map f x) = o b j (F.map f y)
def rel (a : Obj) : Setoid (F.carrier a) where
  r := Agree F o a
  iseqv := ⟨fun _ _ _ _ => rfl, fun h b f j => (h b f j).symm,
    fun h k b f j => (h b f j).trans (k b f j)⟩
theorem stable {a b} (f : C.Hom a b) {x y : F.carrier a} (h : Agree F o a x y) :
    Agree F o b (F.map f x) (F.map f y) := by
  intro c g j; simpa only [F.map_comp] using h c (C.comp f g) j
theorem now {a} (j : Lab a) {x y} (h : Agree F o a x y) : o a j x = o a j y := by
  simpa only [F.map_id] using h a (C.id a) j
/-- O5: maximality ranges over independent relations, not only congruences defined by this quotient. -/
theorem greatest (R : ∀ a, F.carrier a → F.carrier a → Prop)
    (step : ∀ {a b} (f : C.Hom a b) {x y}, R a x y → R b (F.map f x) (F.map f y))
    (reads : ∀ a j {x y}, R a x y → o a j x = o a j y)
    {a x y} (h : R a x y) : Agree F o a x y :=
  fun b f j => reads b j (step f h)
def quotient : Act C where
  carrier a := Quotient (rel F o a)
  map f := Quotient.lift (fun x => Quotient.mk _ (F.map f x)) (fun _ _ h => Quotient.sound (stable F o f h))
  map_id a x := Quotient.inductionOn x (fun x => congrArg (Quotient.mk (rel F o a)) (F.map_id a x))
  map_comp f g x := Quotient.inductionOn x (fun x => congrArg (Quotient.mk _) (F.map_comp f g x))
def project : NatMap F (quotient F o) where
  app a x := Quotient.mk (rel F o a) x
  natural _ _ := rfl
theorem project_onto (a) (y : (quotient F o).carrier a) : ∃ x, (project F o).app a x = y :=
  Quotient.inductionOn y fun x => ⟨x,rfl⟩
theorem project_exact {a x y} : (project F o).app a x = (project F o).app a y ↔ Agree F o a x y :=
  ⟨fun h => @Quotient.exact _ (rel F o a) x y h, fun h => @Quotient.sound _ (rel F o a) x y h⟩
def read (a) (j : Lab a) : (quotient F o).carrier a → Val j :=
  Quotient.lift (o a j) fun _ _ h => now F o j h
@[simp] theorem read_project (a j x) : read F o a j ((project F o).app a x) = o a j x := rfl
/-- Time-indexed experiment behaviour naturally reindexes by precomposition. -/
def Beh : Act C where
  carrier a := (b : Obj) → C.Hom a b → (j : Lab b) → Val j
  map f v c g j := v c (C.comp f g) j
  map_id _ _ := by funext; simp [C.id_comp]
  map_comp _ _ _ := by funext; simp [C.assoc]
def behMap : NatMap F (Beh (C:=C) (Lab:=Lab) (Val:=Val)) where
  app _ x b f j := o b j (F.map f x)
  natural f x := by funext; simp [Beh,F.map_comp]
def image (a) := {v : (Beh (C:=C) (Lab:=Lab) (Val:=Val)).carrier a // ∃ x, (behMap F o).app a x = v}
noncomputable def imageIso (a) : Iso ((quotient F o).carrier a) (image F o a) := by
  classical
  let q := (project F o).app a
  let b := (behMap F o).app a
  have same {x y : F.carrier a} : Agree F o a x y ↔ b x = b y := by
    constructor
    · intro h; funext d f j; exact h d f j
    · intro h d f j; exact congrFun (congrFun (congrFun h d) f) j
  refine ⟨Quotient.lift (fun x => (⟨b x,⟨x,rfl⟩⟩ : image F o a))
      (fun _ _ h => Subtype.ext (same.1 h)), fun y => q y.property.choose, ?_, ?_⟩
  · intro y
    induction y using Quotient.inductionOn with
    | _ x =>
      apply Quotient.sound
      exact same.2 (show ∃ z, b z = b x from ⟨x,rfl⟩).choose_spec
  · intro y
    exact Subtype.ext y.property.choose_spec
variable {G : Act C} (π : NatMap F G)
variable (onto : ∀ a y, ∃ x, π.app a x = y)
variable (other : ∀ a (j : Lab a), G.carrier a → Val j)
variable (obs : ∀ a j x, other a j (π.app a x) = o a j x)
include obs in
theorem compat {a x y} (e : π.app a x = π.app a y) : Agree F o a x y := by
  intro b f j
  rw [←obs,←obs,π.natural,π.natural,e]
noncomputable def factor : NatMap G (quotient F o) where
  app a y := (project F o).app a (onto a y).choose
  natural {a b} f y := by
    apply Quotient.sound
    apply compat F o π other obs
    rw [(onto b _).choose_spec, π.natural, (onto a y).choose_spec]
theorem factor_project (a x) :
    (factor F o π onto other obs).app a (π.app a x) = (project F o).app a x :=
  Quotient.sound (compat F o π other obs (onto a _).choose_spec)
theorem factor_onto (a y) : ∃ u, (factor F o π onto other obs).app a u = y := by
  obtain ⟨x,rfl⟩ := project_onto F o a y
  exact ⟨_, factor_project F o π onto other obs a x⟩
theorem factor_unique (t : NatMap G (quotient F o))
    (e : ∀ a x, t.app a (π.app a x) = (project F o).app a x) :
    t = factor F o π onto other obs := by
  have h : t.app = (factor F o π onto other obs).app := by
    funext a y; obtain ⟨x,rfl⟩ := onto a y
    exact (e a x).trans (factor_project F o π onto other obs a x).symm
  exact NatMap.ext h
end Future
end MST
