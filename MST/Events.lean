import MST.Population
namespace MST
namespace Events
variable {A : Type u} {B : Type v} {I : Type w}
structure Event (A B I : Type _) where
  graph : A → I → B → I → Prop
  partialFn : ∀ {a t b v c w}, graph a t b v → graph a t c w → b = c ∧ v = w
  once : ∀ {a t b v t' c w}, graph a t b v → graph a t' c w → t = t'
  instant : ∀ {a t b v}, graph a t b v → t = v
  origin : ∀ {a t b v a' t' w}, graph a t b v → graph a' t' b w → a = a' ∧ t = t'
structure Dated (A B I : Type _) where
  dom : A → Prop
  out : ∀ a, dom a → B
  atTime : ∀ a, dom a → I
  faithful : ∀ a b ha hb, out a ha = out b hb → a = b
variable {A B I : Type u}
def Dated.event (d : Dated A B I) : Event A B I where
  graph a t b v := ∃ h : d.dom a, d.atTime a h = t ∧ d.out a h = b ∧ t = v
  partialFn := by rintro _ _ _ _ _ _ ⟨h,_,rfl,rfl⟩ ⟨_,_,rfl,rfl⟩; exact ⟨rfl,rfl⟩
  once := by rintro _ _ _ _ _ _ _ ⟨h,rfl,_,_⟩ ⟨_,rfl,_,_⟩; rfl
  instant := by rintro _ _ _ _ ⟨_,_,_,h⟩; exact h
  origin := by
    rintro a t b v a' t' w ⟨ha,ht,hb,_⟩ ⟨ha',ht',hb',_⟩
    obtain rfl := d.faithful _ _ ha ha' (hb.trans hb'.symm)
    exact ⟨rfl,ht.symm.trans ht'⟩
def Occurs (e : Event A B I) (a : A) := ∃ w : I × B, e.graph a w.1 w.2 w.1
noncomputable def Event.dated (e : Event A B I) : Dated A B I where
  dom := Occurs e
  out _ h := h.choose.2
  atTime _ h := h.choose.1
  faithful := by
    intro a b h k same
    have ea := h.choose_spec
    have eb := k.choose_spec
    rw [←same] at eb
    exact (e.origin ea eb).1
theorem event_roundtrip (e : Event A B I) : e.dated.event = e := by
  have eqs : e.dated.event.graph = e.graph := by
    funext a t b v; apply propext; constructor
    · rintro ⟨h,rfl,rfl,rfl⟩; exact h.choose_spec
    · intro h; obtain rfl := e.instant h
      have w : Occurs e a := ⟨⟨t,b⟩,h⟩
      have wt := e.once w.choose_spec h
      have same : w.choose.2 = b := by
        have hw := w.choose_spec
        rw [wt] at hw
        exact (e.partialFn hw h).1
      exact ⟨w,wt,same,rfl⟩
  have extE {e f : Event A B I} (h : e.graph = f.graph) : e = f := by cases e; cases f; cases h; rfl
  exact extE eqs
theorem dated_roundtrip (d : Dated A B I) : d.event.dated = d := by
  have H : ∀ a, Occurs d.event a ↔ d.dom a := by
    intro a; constructor
    · rintro ⟨_,ha,_,_,_⟩; exact ha
    · intro ha; exact ⟨⟨d.atTime a ha,d.out a ha⟩,ha,rfl,rfl,rfl⟩
  have outs : ∀ a (h : Occurs d.event a), h.choose.2 = d.out a ((H a).1 h) :=
    fun _ h => h.choose_spec.choose_spec.2.1.symm
  have times : ∀ a (h : Occurs d.event a), h.choose.1 = d.atTime a ((H a).1 h) :=
    fun _ h => h.choose_spec.choose_spec.1.symm
  have extD {d₁ d₂ : Dated A B I}
      (hd : ∀ a, d₁.dom a ↔ d₂.dom a)
      (ho : ∀ a h, d₁.out a h = d₂.out a ((hd a).1 h))
      (ht : ∀ a h, d₁.atTime a h = d₂.atTime a ((hd a).1 h)) : d₁ = d₂ := by
    cases d₁ with | mk d₁ o₁ t₁ f₁ =>
      cases d₂ with | mk d₂ o₂ t₂ f₂ =>
        have e : d₁ = d₂ := funext fun a => propext (hd a)
        cases e
        have eo : o₁ = o₂ := funext fun a => funext fun h => ho a h
        have et : t₁ = t₂ := funext fun a => funext fun h => ht a h
        cases eo; cases et; rfl
  exact extD H outs times
noncomputable def T1 : Iso (Event A B I) (Dated A B I) :=
  ⟨Event.dated,Dated.event,event_roundtrip,dated_roundtrip⟩
end Events
end MST
