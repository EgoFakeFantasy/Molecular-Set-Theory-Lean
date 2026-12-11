import MST.Population
namespace MST
variable {A : Type u} {B : Type v} {D : Type w}
/-- Chosen pointed endomorphisms, not all basepoint-preserving endomorphisms. -/
structure Selector (A : Type u) where
  run : Option A → Option A
  base : run none = none
  choices : ∀ a, run (some a) = some a ∨ run (some a) = none
namespace Selector
theorem ext {s t : Selector A} (h : ∀ a, s.run a = t.run a) : s = t := by
  cases s; cases t; congr; exact funext h
noncomputable def encode (X : A → Prop) : Selector A := by
  classical
  refine ⟨(fun | none => none | some a => if X a then some a else none), rfl, ?_⟩
  intro a
  by_cases h : X a <;> simp [h]
def decode (s : Selector A) (a : A) : Prop := s.run (some a) = some a
@[simp] theorem encode_some (X : A → Prop) (a : A) [Decidable (X a)] :
    (encode X).run (some a) = if X a then some a else none := by
  by_cases h : X a <;> simp [encode,h]
@[simp] theorem decode_encode (X : A → Prop) : decode (encode X) = X := by
  classical
  funext a
  apply propext
  by_cases h : X a <;> simp [decode,h]
@[simp] theorem encode_decode (s : Selector A) : encode (decode s) = s := by
  classical
  apply ext; intro a; cases a with
  | none => exact s.base.symm
  | some a =>
    rcases s.choices a with h | h <;> simp [decode,h]
noncomputable def S1 : Iso (A → Prop) (Selector A) :=
  ⟨encode,decode,decode_encode,encode_decode⟩
theorem compose_encode (X Y : A → Prop) :
    (encode X).run ∘ (encode Y).run = (encode fun a => X a ∧ Y a).run := by
  classical
  funext z
  cases z with
  | none => rfl
  | some a =>
    by_cases hx : X a <;> by_cases hy : Y a <;> simp [encode,hx,hy]
theorem idempotent (s : Selector A) : s.run ∘ s.run = s.run := by
  calc s.run ∘ s.run = (encode (decode s)).run ∘ (encode (decode s)).run := by simp
       _ = (encode fun a => decode s a ∧ decode s a).run := compose_encode _ _
       _ = s.run := by simp
noncomputable def S2 (I : Type w) : Iso (I → A → Prop) (I → Selector A) :=
  ⟨fun X t => encode (X t), fun H t => decode (H t),
   fun X => funext fun t => decode_encode (X t), fun H => funext fun t => encode_decode (H t)⟩
def forwardImage (f : A → B) (X : A → Prop) : B → Prop := fun b => ∃ a, X a ∧ f a = b
def Square (f : A → B) (X : A → Prop) (Y : B → Prop) : Prop :=
  Option.map f ∘ (encode X).run = (encode Y).run ∘ Option.map f
theorem S3 (f : A → B) (X : A → Prop) (Y : B → Prop) :
    Square f X Y ↔ X = Y ∘ f := by
  classical
  constructor
  · intro he; funext a; apply propext
    have h := congrFun he (some a)
    by_cases hx : X a <;> by_cases hy : Y (f a) <;>
      simp_all [encode]
  · rintro rfl; funext z; cases z with
    | none => rfl
    | some a => by_cases h : Y (f a) <;> simp [encode,h]
theorem all_squares_iff (f : A → B) :
    (∀ X : A → Prop, ∃ Y : B → Prop, Square f X Y) ↔ (∀ ⦃a b⦄, f a = f b → a = b) := by
  constructor
  · intro h a b hab
    obtain ⟨Y,hY⟩ := h (fun z => z = a)
    have E := (S3 _ _ _).1 hY
    have ha : Y (f a) := Eq.mp (congrFun E a) rfl
    have hb : Y (f b) := hab ▸ ha
    exact (Eq.mpr (congrFun E b) hb).symm
  · intro inj X; refine ⟨forwardImage f X, (S3 _ _ _).2 ?_⟩
    funext a; apply propext
    exact ⟨fun h => ⟨a,h,rfl⟩, fun ⟨z,h,e⟩ => inj e ▸ h⟩
noncomputable def push (f : A → B) (s : Selector A) : Selector B := encode (forwardImage f (decode s))
@[simp] theorem push_encode (f : A → B) (X : A → Prop) :
    push f (encode X) = encode (forwardImage f X) := by simp [push]
theorem push_id (s : Selector A) : push id s = s  := by
  have h : forwardImage id (decode s) = decode s := by
    funext a; apply propext
    exact ⟨fun ⟨z,h,e⟩ => (show z = a from e) ▸ h, fun h => ⟨a,h,rfl⟩⟩
  exact (congrArg encode h).trans (encode_decode s)
theorem push_comp (f : A → B) (g : B → D) (s : Selector A) : push (g ∘ f) s = push g (push f s) := by
  simp only [push,decode_encode]
  apply congrArg encode; funext d; apply propext
  exact ⟨fun ⟨a,h,e⟩ => ⟨f a,⟨a,h,rfl⟩,e⟩,
         fun ⟨b,⟨a,h,e⟩,eb⟩ => ⟨a,h,by simpa [Function.comp_def,e] using eb⟩⟩
end Selector
end MST
