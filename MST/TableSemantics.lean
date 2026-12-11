import MST.FreeMap
import MST.Kan

/-! Semantics of arbitrary finite local tables. Ordered heterogeneous
tuples are indexed by literal words, not by reassociated product types. -/
namespace MST.Diagrams.Tables
universe u v w z
variable {A R T : Type u}
variable (K : A → Type v)

inductive Tuple : Word A T → Type (max u v)
  | nil : Tuple []
  | cons {s t w} : K s → Tuple w → Tuple ((s,t)::w)
variable {K} {a b c d e k : Word A T}
local notation "X" => Tuple K

def join : {a : Word A T} → X a → X b → X (a++b)
 | _,.nil,y => y
 | _,.cons x xs,y => .cons x (join xs y)

def split : (a : Word A T) → X (a++b) → X a × X b
 | [],y => (.nil,y)
 | (_,_)::w,.cons x xs =>
   let p := split w xs
   (.cons x p.1,p.2)

@[simp] theorem split_join (x : X a) (y : X b) : split a (join x y) = (x,y) := by
  induction x with
  | nil => rfl
  | cons _ _ ih => simp [join,split,ih]

@[simp] theorem join_split (x : X (a++b)) : join (split a x).1 (split a x).2 = x := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    rcases p with ⟨i,t⟩
    cases x with
    | cons _ xs => simp [join,split,ih xs]

theorem cut (x : X (a++b)) : ∃ y : X a, ∃ z : X b, x = join y z :=
  ⟨_,_,(join_split x).symm⟩

def tr (p : a=b) (x : X a) : X b := p ▸ x

@[simp] theorem tr_cons {s : A} {t : T} (p : a=b) (x : K s) (y : X a) :
    tr (congrArg ((s,t)::·) p) (.cons x y) = .cons x (tr p y) := by cases p; rfl

@[simp] theorem tr_assoc (x : X a) (y : X b) (z : X c) :
    tr (List.append_assoc ..) (join (join x y) z) = join x (join y z) := by
  induction x with
  | nil => rfl
  | @cons s t w x xs ih =>
    change tr (congrArg ((s,t)::·) (List.append_assoc w b c)) (.cons x (join (join xs y) z)) = _
    rw [tr_cons (List.append_assoc w b c),ih]; rfl

@[simp] theorem tr_unit (x : X a) :
    tr (List.append_nil a) (join x .nil) = x := by
  induction x with
  | nil => rfl
  | @cons s t w x xs ih =>
    change tr (congrArg ((s,t)::·) (List.append_nil w)) (.cons x (join xs .nil)) = _
    rw [tr_cons (List.append_nil w),ih]

@[simp] theorem tr_back (p : a=b) (x : X a) : tr p.symm (tr p x) = x := by cases p; rfl

abbrev Maps (K : A → Type v) (a b : Word A T) := Tuple K a → Tuple K b

theorem ends (p : a=c) (q : b=d) (f : Maps K a b) (x : X a) :
    reends (Maps K) p q f (tr p x) = tr q (f x) := by cases p; cases q; rfl

theorem endsLeft (q : b=d) (f : Maps K a b) (x : X a) :
    reends (Maps K) rfl q f x = tr q (f x) := ends rfl q f x

def par (f : Maps K a b) (g : Maps K c d) : Maps K (a++c) (b++d) :=
  fun x => join (f (split a x).1) (g (split a x).2)
def exchange (a b : Word A T) : Maps K (a++b) (b++a) :=
  fun x => join (split a x).2 (split a x).1

@[simp] theorem par_join (f : Maps K a b) (g : Maps K c d) (x : X a) (y : X c) :
    par f g (join x y) = join (f x) (g y) := by simp [par]
@[simp] theorem exch_join (x : X a) (y : X b) :
    exchange a b (join x y) = join y x := by simp [exchange]

def delay (s : A) (t u : T) : Maps K [(s,t)] [(s,u)]
  | .cons x .nil => .cons x .nil

variable (S : Ports.Signature A R) (le : T → T → Prop)
abbrev Inputs (K : A → Type v) (S : Ports.Signature A R) (T : Type u) :=
  ∀ r t, Maps K (atDate (T:=T) t (S.inputs r)) (atDate t (S.outputs r))
variable (D : Inputs K S T)
def ops : Operations S le (Maps K) where
  idn _ := id
  atom := D
  wait a t u _ := delay a t u
  comp f g := g ∘ f
  tens := par
  exch := exchange

variable (lr : ∀ t,le t t) (lt : ∀ {s t u},le s t→le t u→le s u)

theorem laws : (ops S le D).Laws lr lt where
  assoc _ _ _ := rfl
  left _ := rfl
  right _ := rfl
  par_assoc f g h := by
    funext t
    obtain ⟨x,r,rfl⟩ := cut t
    obtain ⟨y,z,rfl⟩ := cut r
    dsimp only [ops]
    rw [←tr_assoc,ends,par_join,par_join,tr_assoc,tr_assoc,par_join,par_join]
  par_left f := by
    funext t
    exact par_join id f .nil t
  par_right f := by
    funext x
    dsimp only [ops]
    conv => lhs; arg -1; rw [←tr_unit x]
    rw [ends,par_join]
    exact tr_unit _
  par_id a b := by
    funext t
    obtain ⟨x,y,rfl⟩ := cut t
    exact par_join id id x y
  interchange f g p q := by
    funext t
    obtain ⟨x,y,rfl⟩ := cut t
    simp only [ops,Function.comp_apply,par_join]
  natural f g := by
    funext t
    obtain ⟨x,y,rfl⟩ := cut t
    simp only [ops,Function.comp_apply,par_join,exch_join]
  invol a b := by
    funext t
    obtain ⟨x,y,rfl⟩ := cut t
    simp only [ops,Function.comp_apply,exch_join,id_eq]
  unit_left a := by
    funext x
    dsimp only [ops]
    exact (ends rfl (List.append_nil a) (exchange [] a) (join .nil x)).trans
      ((congrArg (tr (List.append_nil a)) (exch_join .nil x)).trans (tr_unit x))
  unit_right a := by
    funext x
    dsimp only [ops]
    conv => lhs; arg -1; rw [←tr_unit x]
    rw [ends,exch_join]; rfl
  hex a b c := by
    funext t
    obtain ⟨x,r,rfl⟩ := cut t
    obtain ⟨y,z,rfl⟩ := cut r
    dsimp only [ops]
    rw [exch_join]
    conv => rhs; arg -1; rw [←tr_assoc]
    rw [ends,Function.comp_apply]
    have e := endsLeft (List.append_assoc b a c) (par (exchange a b) id) (join (join x y) z)
    rw [e,par_join,exch_join,tr_assoc,par_join,exch_join]
    exact (tr_back (List.append_assoc b c a) (join (join y z) x)).symm.trans
      (congrArg (tr (List.append_assoc b c a).symm) (tr_assoc y z x))
  W0 s t := by
    funext x; cases x with | cons _ xs => cases xs; rfl
  W1 s _ _ _ p q := by
    funext x; cases x with | cons _ xs => cases xs; rfl

abbrev diagrams : Cat (Word A T) where
  Hom := Free.Hom S lr lt
  id := (Free.ops S lr lt).idn
  comp := (Free.ops S lr lt).comp
  id_comp := (Free.laws S lr lt).left
  comp_id := (Free.laws S lr lt).right
  assoc := (Free.laws S lr lt).assoc

def interpret : Act (diagrams S le lr lt) where
  carrier := Tuple K
  map f := Free.descend (ops S le D) (laws S le D lr lt) f
  map_id _ _ := rfl
  map_comp f g x := congrFun ((Free.descend_preserves _ (laws S le D lr lt)).comp f g) x

/-- No global nonemptiness assumption on the local spaces is needed. -/
theorem table_criterion (a b : Word A T) :
    Nonempty (Maps K a b) ↔ (¬ Nonempty (X a)) ∨ Nonempty (X b) := by
  classical
  constructor
  · rintro ⟨f⟩
    by_cases h : Nonempty (X a)
    · exact Or.inr (h.elim fun x => ⟨f x⟩)
    · exact Or.inl h
  · rintro (h|hy)
    · exact ⟨fun x => (h ⟨x⟩).elim⟩
    · exact hy.elim (fun y => ⟨fun _ => y⟩)

variable (catalogue : ∀ s, List (K s))
def enumerate : (a : Word A T) → List (X a)
 | [] => [.nil]
 | (s,_)::w => (catalogue s).flatMap fun x => (enumerate w).map (Tuple.cons x)

theorem enumerate_exact (all : ∀ s x, x ∈ catalogue s) (x : X a) :
    x ∈ enumerate catalogue a := by
  induction x with
  | nil => simp [enumerate]
  | @cons s t w x xs ih =>
    rw [enumerate]
    exact List.mem_flatMap.2 ⟨_, all s x,List.mem_map.2 ⟨xs,ih,rfl⟩⟩

variable {J : Word A T → Type w}
variable {V : {a : Word A T} → J a → Type z}
variable (o : (a : Word A T) → (j : J a) → Tuple K a → V j)

def behavior : Act (diagrams S le lr lt) :=
  Future.quotient (interpret S le D lr lt) (Lab:=J) (Val:=V) o

def projection : NatMap (interpret S le D lr lt) (behavior S le D lr lt o) :=
  Future.project (interpret S le D lr lt) (Lab:=J) (Val:=V) o

theorem finite_behavior (all : ∀ s x, x ∈ catalogue s)
    (q : (behavior S le D lr lt o).carrier a) :
    q ∈ (enumerate catalogue a).map ((projection S le D lr lt o).app a) := by
  obtain ⟨x,rfl⟩ := Future.project_onto (interpret S le D lr lt) (Lab:=J) (Val:=V) o a q
  exact List.mem_map.2 ⟨x,enumerate_exact catalogue all x,rfl⟩

def recover (a : Word A T) :
    Iso (Coend.L (behavior S le D lr lt o) (Yoneda.y (diagrams S le lr lt) a))
      ((behavior S le D lr lt o).carrier a) :=
  Coend.repIso (behavior S le D lr lt o) a

theorem recover_action (f : Free.Hom S lr lt a b)
    (x : Coend.L (behavior S le D lr lt o) (Yoneda.y (diagrams S le lr lt) a)) :
    (recover S le D lr lt o b).toFun
      (Coend.map _ _ (Yoneda.arrow (diagrams S le lr lt) (a:=a) (b:=b) f) x) =
    (behavior S le D lr lt o).map f ((recover S le D lr lt o a).toFun x) :=
  Coend.rep_natural (behavior S le D lr lt o) f x
end MST.Diagrams.Tables
