import MST.DiagramSyntax
import Mathlib.Data.Multiset.AddSub
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
namespace MST.Diagrams
universe u v
variable {A R T : Type u} {sig : Ports.Signature A R} {le : T → T → Prop}
local notation "D" => Term sig le
/-- Each occurrence records both ordered port lists, including empty lists.
A graph test may choose colors freely; colors flow unchanged through a wire. -/
structure Mark (R T : Type u) (X : Type v) where
  tag : R
  clock : T
  ins : List X
  outs : List X
abbrev Bag (R T : Type u) (X : Type v) := Multiset (Mark R T X)
variable {X : Type v}
abbrev Test := List X → List X → Bag R T X → Prop
def ident (n : Nat) : Test (X:=X) (R:=R) (T:=T) := fun x y v => x.length=n ∧ y=x ∧ v=0
def switch (m n : Nat) : Test (X:=X) (R:=R) (T:=T) := fun x y v =>
  ∃ a b : List X, a.length=m ∧ b.length=n ∧ x=a++b ∧ y=b++a ∧ v=0
def seqTest (p q : Test (X:=X) (R:=R) (T:=T)) : Test (X:=X) (R:=R) (T:=T) := fun x z v =>
  ∃ y v₁ v₂, p x y v₁ ∧ q y z v₂ ∧ v=v₁+v₂
def parTest (p q : Test (X:=X) (R:=R) (T:=T)) : Test (X:=X) (R:=R) (T:=T) := fun x y v =>
  ∃ a b c d v₁ v₂, p a c v₁ ∧ q b d v₂ ∧ x=a++b ∧ y=c++d ∧ v=v₁+v₂
def traceTest {a b} : D a b → Test (X:=X) (R:=R) (T:=T)
  | .id a => ident a.length
  | .wait .. => ident 1
  | .event r t => fun x y v => x.length=(sig.inputs r).length ∧
      y.length=(sig.outputs r).length ∧ v={⟨r,t,x,y⟩}
  | .exchange a b => switch a.length b.length
  | .seq p q => seqTest (traceTest p) (traceTest q)
  | .par p q => parTest (traceTest p) (traceTest q)

theorem test_sized {a b} (p : D a b) {x y : List X} {v} (h : traceTest p x y v) :
    x.length=a.length ∧ y.length=b.length := by
  induction p generalizing x y v with
  | id => obtain ⟨s,rfl,_⟩ := h; exact ⟨s,s⟩
  | wait => obtain ⟨s,rfl,_⟩ := h; exact ⟨s,s⟩
  | event => simpa [atDate] using And.intro h.1 h.2.1
  | exchange => obtain ⟨a,b,ha,hb,rfl,rfl,_⟩ := h; simp [ha,hb]
  | seq p q ih jh => obtain ⟨_,_,_,h,k,_⟩ := h; exact ⟨(ih h).1,(jh k).2⟩
  | par p q ih jh =>
    obtain ⟨_,_,_,_,_,_,h,k,rfl,rfl,_⟩ := h
    simp [(ih h).1,(ih h).2,(jh k).1,(jh k).2]

@[simp] theorem test_cast {a b c d} (h:a=c) (k:b=d) (p:D a b) :
    traceTest (X:=X) (changeEnds h k p) = traceTest p := by cases h; cases k; rfl
private theorem test_ext {p q : Test (X:=X) (R:=R) (T:=T)}
    (h : ∀ x y v, p x y v ↔ q x y v) : p=q := funext fun x => funext fun y => funext fun v => propext (h x y v)
theorem assocTest (p q r : Test (X:=X) (R:=R) (T:=T)) :
    seqTest (seqTest p q) r = seqTest p (seqTest q r) := by
  apply test_ext; intro x y v; constructor
  · rintro ⟨_,_,c,⟨t,a,b,A,B,rfl⟩,C,rfl⟩
    exact ⟨t,a,b+c,A,⟨_,_,_,B,C,rfl⟩,add_assoc ..⟩
  · rintro ⟨_,a,_,A,⟨t,b,c,B,C,rfl⟩,rfl⟩
    exact ⟨t,a+b,c,⟨_,_,_,A,B,rfl⟩,C,(add_assoc ..).symm⟩

theorem assocPar (p q r : Test (X:=X) (R:=R) (T:=T)) :
    parTest (parTest p q) r = parTest p (parTest q r) := by
  apply test_ext; intro x y v; constructor
  · rintro ⟨_,u,_,w,_,m,⟨a,b,c,d,k,l,A,B,rfl,rfl,rfl⟩,C,rfl,rfl,rfl⟩
    exact ⟨a,b++u,c,d++w,k,l+m,A,⟨_,_,_,_,_,_,B,C,rfl,rfl,rfl⟩,List.append_assoc ..,List.append_assoc ..,add_assoc ..⟩
  · rintro ⟨u,_,w,_,m,_,A,⟨a,b,c,d,k,l,B,C,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨u++a,b,w++c,d,m+k,l,⟨_,_,_,_,_,_,A,B,rfl,rfl,rfl⟩,C,(List.append_assoc ..).symm,(List.append_assoc ..).symm,(add_assoc ..).symm⟩

theorem split_lengths {l : List X} {a b : Nat} (h : l.length=a+b) :
    ∃ x y : List X, x.length=a ∧ y.length=b ∧ l=x++y := by
  refine ⟨l.take a,l.drop a,?_,?_,(List.take_append_drop ..).symm⟩
  · simp [List.length_take,h]
  · simp [h]
theorem seqLeft {a b} (p : D a b) :
    seqTest (ident a.length) (traceTest (X:=X) p) = traceTest p := by
  apply test_ext; intro x y v; constructor
  · rintro ⟨_,_,v,⟨_,rfl,rfl⟩,h,rfl⟩; simpa using h
  · intro h; exact ⟨_,0,_,⟨(test_sized _ h).1,rfl,rfl⟩,h,(zero_add _).symm⟩
theorem seqRight {a b} (p : D a b) :
    seqTest (traceTest (X:=X) p) (ident b.length) = traceTest p := by
  apply test_ext; intro x y v; constructor
  · rintro ⟨_,v,_,h,⟨_,rfl,rfl⟩,rfl⟩; simpa using h
  · intro h; exact ⟨_,_,0,h,⟨(test_sized _ h).2,rfl,rfl⟩,(add_zero _).symm⟩

theorem parLeft (p : Test (X:=X) (R:=R) (T:=T)) : parTest (ident 0) p = p := by
  apply test_ext; intro x y v; constructor
  · rintro ⟨a,b,_,c,_,k,⟨h,rfl,rfl⟩,P,rfl,rfl,rfl⟩
    have hh := List.length_eq_zero_iff.1 h; simpa [hh] using P
  · intro h; exact ⟨[],x,[],y,0,v,⟨rfl,rfl,rfl⟩,h,rfl,rfl,(zero_add _).symm⟩
theorem parRight (p : Test (X:=X) (R:=R) (T:=T)) : parTest p (ident 0) = p := by
  apply test_ext; intro x y v; constructor
  · rintro ⟨x,a,y,_,k,_,P,⟨h,rfl,rfl⟩,rfl,rfl,rfl⟩
    have hh := List.length_eq_zero_iff.1 h; simpa [hh] using P
  · intro h; exact ⟨x,[],y,[],v,0,h,⟨rfl,rfl,rfl⟩,(List.append_nil _).symm,(List.append_nil _).symm,(add_zero _).symm⟩
theorem parIdent (m n : Nat) : parTest (ident m) (ident n) = ident (R:=R) (T:=T) (X:=X) (m+n) := by
  apply test_ext; intro x y v; constructor
  · rintro ⟨a,b,_,_,_,_,⟨ha,rfl,rfl⟩,⟨hb,rfl,rfl⟩,rfl,rfl,rfl⟩; simp [ident,ha,hb]
  · rintro ⟨h,rfl,rfl⟩; obtain ⟨a,b,ha,hb,rfl⟩ := split_lengths h
    exact ⟨_,_,_,_,0,0,⟨ha,rfl,rfl⟩,⟨hb,rfl,rfl⟩,rfl,rfl,(zero_add _).symm⟩

theorem switchCancel (m n : Nat) :
    seqTest (switch m n) (switch n m) = ident (R:=R) (T:=T) (X:=X) (m+n) := by
  apply test_ext; intro x y v; constructor
  · rintro ⟨_,_,_,⟨a,b,ha,hb,rfl,rfl,rfl⟩,⟨c,d,hc,_,e,rfl,rfl⟩,rfl⟩
    obtain ⟨rfl,rfl⟩ := List.append_inj e (hb.trans hc.symm)
    simp [ident,ha,hb]
  · rintro ⟨h,rfl,rfl⟩; obtain ⟨a,b,ha,hb,rfl⟩ := split_lengths h
    exact ⟨_,0,0,⟨a,b,ha,hb,rfl,rfl,rfl⟩,⟨b,a,hb,ha,rfl,rfl,rfl⟩,(zero_add _).symm⟩

theorem switchLeft (n:Nat) : switch 0 n = ident (R:=R) (T:=T) (X:=X) n := by
  apply test_ext; intro x y v; constructor
  · rintro ⟨a,b,ha,hb,rfl,rfl,rfl⟩; have := List.length_eq_zero_iff.1 ha; subst a; simp [ident,hb]
  · rintro ⟨h,rfl,rfl⟩; exact ⟨[],_,rfl,h,rfl,(List.append_nil _).symm,rfl⟩
theorem switchRight (n:Nat) : switch n 0 = ident (R:=R) (T:=T) (X:=X) n := by
  apply test_ext; intro x y v; constructor
  · rintro ⟨a,b,ha,hb,rfl,rfl,rfl⟩; have := List.length_eq_zero_iff.1 hb; subst b; simp [ident,ha]
  · rintro ⟨h,rfl,rfl⟩; exact ⟨_,[],h,rfl,(List.append_nil _).symm,rfl,rfl⟩
theorem interchangeTest {a b c d e f} (P:D a b) (Q:D b c) (U:D d e) (V:D e f) :
    seqTest (parTest (traceTest (X:=X) P) (traceTest U)) (parTest (traceTest Q) (traceTest V)) =
    parTest (seqTest (traceTest P) (traceTest Q)) (seqTest (traceTest U) (traceTest V)) := by
  apply test_ext; intro x y v; constructor
  · rintro ⟨_,_,_,⟨a,b,c,d,m,n,A,B,rfl,rfl,rfl⟩,⟨c',d',e,f,k,l,C,E,h,rfl,rfl⟩,rfl⟩
    obtain ⟨rfl,rfl⟩ := List.append_inj h ((test_sized _ A).2.trans (test_sized _ C).1.symm)
    exact ⟨_,_,_,_,m+k,n+l,⟨_,_,_,A,C,rfl⟩,⟨_,_,_,B,E,rfl⟩,rfl,rfl,by ac_rfl⟩
  · rintro ⟨a,b,c,d,_,_,⟨u,m,n,A,B,rfl⟩,⟨w,k,l,C,E,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨u++w,m+k,n+l,⟨_,_,_,_,_,_,A,C,rfl,rfl,rfl⟩,⟨_,_,_,_,_,_,B,E,rfl,rfl,rfl⟩,by ac_rfl⟩
theorem naturalTest {a b c d} (p:D a b) (q:D c d) :
    seqTest (switch a.length c.length) (parTest (traceTest (X:=X) q) (traceTest p)) =
    seqTest (parTest (traceTest p) (traceTest q)) (switch b.length d.length) := by
  apply test_ext; intro x y v; constructor
  · rintro ⟨_,_,_,⟨i,j,hi,hj,rfl,rfl,rfl⟩,⟨j',i',u,w,m,n,A,B,h,rfl,rfl⟩,rfl⟩
    obtain ⟨rfl,rfl⟩ := List.append_inj h (hj.trans (test_sized _ A).1.symm)
    exact ⟨w++u,n+m,0,⟨_,_,_,_,_,_,B,A,rfl,rfl,rfl⟩,⟨w,u,(test_sized _ B).2,(test_sized _ A).2,rfl,rfl,rfl⟩,by simp [add_comm]⟩
  · rintro ⟨_,_,_,⟨i,j,u,w,m,n,A,B,rfl,rfl,rfl⟩,⟨u',w',hu,_,h,rfl,rfl⟩,rfl⟩
    obtain ⟨rfl,rfl⟩ := List.append_inj h ((test_sized _ A).2.trans hu.symm)
    exact ⟨j++i,0,n+m,⟨_,_,(test_sized _ A).1,(test_sized _ B).1,rfl,rfl,rfl⟩,⟨_,_,_,_,_,_,B,A,rfl,rfl,rfl⟩,by simp [add_comm]⟩
theorem hexTest (a b c : Nat) :
    switch a (b+c) = seqTest (parTest (switch a b) (ident c)) (parTest (ident b) (switch (R:=R) (T:=T) (X:=X) a c)) := by
  apply test_ext; intro x y v; constructor
  · rintro ⟨u,bc,hu,hbc,rfl,rfl,rfl⟩
    obtain ⟨w,z,hw,hz,rfl⟩ := split_lengths hbc
    refine ⟨(w++u)++z,0,0,?_,?_,by simp⟩
    · exact ⟨u++w,z,w++u,z,0,0,⟨u,w,hu,hw,rfl,rfl,rfl⟩,⟨hz,rfl,rfl⟩,(List.append_assoc ..).symm,rfl,by simp⟩
    · exact ⟨w,u++z,w,z++u,0,0,⟨hw,rfl,rfl⟩,⟨u,z,hu,hz,rfl,rfl,rfl⟩,List.append_assoc ..,List.append_assoc ..,by simp⟩
  · rintro ⟨_,_,_,⟨_,z,_,_,_,_,⟨u,w,hu,hw,rfl,rfl,rfl⟩,⟨hz,rfl,rfl⟩,rfl,rfl,rfl⟩,
      ⟨w',_,_,_,_,_,⟨hw',rfl,rfl⟩,⟨u',z',hu',_,rfl,rfl,rfl⟩,e,rfl,rfl⟩,rfl⟩
    rw [List.append_assoc] at e
    have e₁ := List.append_inj e (hw.trans hw'.symm)
    have e₂ := List.append_inj e₁.2 (hu.trans hu'.symm)
    refine ⟨u,w++z',hu,by simp_all,?_,?_,by simp⟩
    · simp_all [List.append_assoc]
    · simp_all [List.append_assoc]

/-- All equations, including interchange, symmetry naturality and the hexagon,
preserve every colored history test, with exact multiplicities of scalar
events. This direction requires neither acyclic representation nor an
assumption of diagram coherence. -/
theorem test_invariant {lr lt} {a b} {p q : D a b} (h : Eqn lr lt p q) :
    traceTest (X:=X) p = traceTest q := by
  induction h with
  | refl => rfl
  | sym _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | seq _ _ h k => simp only [traceTest,h,k]
  | par _ _ h k => simp only [traceTest,h,k]
  | assoc => apply assocTest
  | left => apply seqLeft
  | right => apply seqRight
  | par_assoc => simp only [test_cast,traceTest]; apply assocPar
  | par_left => apply parLeft
  | par_right => simp only [test_cast,traceTest]; apply parRight
  | par_id => simp only [traceTest,List.length_append]; apply parIdent
  | interchange => apply interchangeTest
  | natural => apply naturalTest
  | invol => simp only [traceTest,List.length_append]; apply switchCancel
  | unit_left => simp only [test_cast,traceTest]; apply switchLeft
  | unit_right => simp only [test_cast,traceTest]; apply switchRight
  | hex => simp only [test_cast,traceTest,List.length_append]; apply hexTest
  | W0 => rfl
  | W1 _ h j =>
    apply test_ext; intro x y v; constructor
    · rintro ⟨_,_,_,⟨hl,rfl,rfl⟩,⟨_,rfl,rfl⟩,rfl⟩; exact ⟨hl,rfl,zero_add _⟩
    · rintro ⟨hl,rfl,rfl⟩; exact ⟨_,0,0,⟨hl,rfl,rfl⟩,⟨hl,rfl,rfl⟩,(zero_add _).symm⟩
end MST.Diagrams
