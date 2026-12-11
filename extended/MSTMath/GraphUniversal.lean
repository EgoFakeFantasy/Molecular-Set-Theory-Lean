import MSTMath.GraphCompleteness
import MSTMath.GraphPresentation
noncomputable section
namespace MST.Wires
open MST.Diagrams MST.Diagrams.Free
universe u v
set_option autoImplicit false
variable {A R T : Type u} {S : Ports.Signature A R} {le : T → T → Prop}
variable {lr : ∀ t,le t t} {lt : ∀ {s t u},le s t→le t u→le s u}
variable {a b : Word A T} {p q : Term S le a b}

open MST.Ports

/-- A genuine finite unnumbered net with specified boundary words.
It contains no term, chosen topological ordering or regularity witness. -/
structure Web (S:Signature A R) (le:T → T → Prop) (a b:Word A T) where
  E : Type
  finite : Fintype E
  label : E → R × T
  net : (Interfaces.mk S label a b).Net le

namespace Web
variable {x y z : Web S le a b}
abbrev iface (x:Web S le a b) := Interfaces.mk S x.label a b

def transport (ar:R → List A) (w:Word A T) (e:x.E ≃ y.E)
    (lab:∀ i,x.label i=y.label (e i)) :
    (endPos w ⊕ x.iface.Slots ar) ≃ (endPos w ⊕ y.iface.Slots ar) :=
  (Equiv.refl _).sumCongr (Equiv.sigmaCongr e (fun i =>
    finCongr (congrArg (fun k:R×T => (ar k.1).length) (lab i))))

structure Iso (x y:Web S le a b) where
  vertex : x.E ≃ y.E
  labels : ∀ i, x.label i=y.label (vertex i)
  wires : ∀ i, y.net.wire (transport (x:=x) (y:=y) S.outputs a vertex labels i) =
    transport (x:=x) (y:=y) S.inputs b vertex labels (x.net.wire i)
namespace Iso
def refl (x:Web S le a b) : Iso x x where
  vertex := Equiv.refl _
  labels _ := rfl
  wires i := by
    have e (ar:R→List A) (w:Word A T) (j:endPos w ⊕ x.iface.Slots ar) :
        transport (x:=x) (y:=x) ar w (Equiv.refl _) (fun _=>rfl) j=j := by
      rcases j with i|⟨v,k⟩ <;> rfl
    rw [e,e]
def trans (i:Iso x y) (j:Iso y z) : Iso x z where
  vertex := i.vertex.trans j.vertex
  labels v := (i.labels v).trans (j.labels _)
  wires s := by
    have h (ar:R→List A) (w:Word A T) (s:endPos w ⊕ x.iface.Slots ar) :
        transport (x:=x) (y:=z) ar w (i.vertex.trans j.vertex) (fun v=>(i.labels v).trans (j.labels _)) s =
          transport (x:=y) (y:=z) ar w j.vertex j.labels
            (transport (x:=x) (y:=y) ar w i.vertex i.labels s) := by
      rcases s with k|⟨v,k⟩ <;> rfl
    rw [h,h,j.wires,i.wires]
def symm (i:Iso x y) : Iso y x where
  vertex := i.vertex.symm
  labels v := by rw [i.labels,i.vertex.apply_symm_apply]
  wires s := by
    have cancel (ar:R→List A) (w:Word A T) (s:endPos w ⊕ y.iface.Slots ar)
        (k:∀u,y.label u=x.label (i.vertex.symm u)) :
        transport (x:=x) (y:=y) ar w i.vertex i.labels
          (transport (x:=y) (y:=x) ar w i.vertex.symm k s) = s := by
      rcases s with j|⟨v,j⟩
      · rfl
      · apply congrArg Sum.inr; apply Sigma.ext (i.vertex.apply_symm_apply v)
        have F {m n:Nat} {i:Fin m} {j:Fin n} (h:m=n) (e:i.val=j.val) : HEq i j := by
          subst n; exact heq_of_eq (Fin.ext e)
        refine F ?_ ?_
        change (ar (y.label (i.vertex (i.vertex.symm v))).1).length=_
        rw [i.vertex.apply_symm_apply]
        rfl
    apply (transport (x:=x) (y:=y) S.inputs b i.vertex i.labels).injective
    rw [←i.wires,cancel,cancel]
end Iso

def setoid (S:Signature A R) (le:T → T → Prop) (a b:Word A T) : Setoid (Web S le a b) where
  r x y := Nonempty (Iso x y)
  iseqv := ⟨fun x=>⟨Iso.refl x⟩,fun h=>h.map Iso.symm,fun f g=>f.map2 Iso.trans g⟩

def Arrow (S:Signature A R) (le:T → T → Prop) (a b:Word A T) :=
  Quotient (setoid S le a b)
def toArrow (x:Web S le a b) : Arrow S le a b := Quotient.mk _ x
theorem arrow_eq : x.toArrow=y.toArrow ↔ Nonempty (Iso x y) :=
  ⟨Quotient.exact (s:=setoid S le a b),Quotient.sound (s:=setoid S le a b)⟩

variable (lr : ∀ t,le t t) (lt : ∀ {s t u},le s t→le t u→le s u)
def termWeb (p:Term S le a b) : Web S le a b :=
  ⟨Occ p, finiteOcc p, tag p, denotation lr lt p⟩
theorem represent (x:Web S le a b) :
    ∃ p:Term S le a b,Nonempty (Iso x (termWeb lr lt p)) := by
  letI := x.finite
  obtain ⟨v,G,p,h,⟨P⟩⟩ := x.net.present_unnumbered
  let e : x.E ≃ Occ p := v.symm.trans P.vertex
  have he (i:x.E) : x.label i=tag p (e i) := by
    exact (congrArg x.label (v.apply_symm_apply i)).symm.trans (P.labels _)
  have H (ar:R→List A) (w:Word A T) (s:endPos w ⊕ ((i:Fin (Fintype.card x.E)) ×
      Fin (ar (x.label (v i)).1).length)) :
      transport (x:=x) (y:=termWeb lr lt p) ar w e he (x.iface.transfer v w ar s) =
        Frame.Network.castPorts ar w P.vertex P.labels s := by
    rcases s with j|⟨i,j⟩
    · rfl
    · apply congrArg Sum.inr
      have v' : e (v i) = P.vertex i := congrArg P.vertex (v.symm_apply_apply i)
      apply Sigma.ext v'
      have F {m n:Nat} {i:Fin m} {j:Fin n} (h:m=n) (e:i.val=j.val) : HEq i j := by
        subst n; exact heq_of_eq (Fin.ext e)
      refine F ?_ ?_
      change (ar (tag p (e (v i))).1).length=_
      rw [v']
      all_goals rfl
  refine ⟨p,⟨e,he,?_⟩⟩
  intro i
  obtain ⟨s,rfl⟩ := (x.iface.srcBack v).surjective i
  rw [←h s]
  exact (congrArg (interpret p) (H S.outputs a s)).trans ((P.wires s).trans (H S.inputs b _).symm)

def draw (p:Term S le a b) := (termWeb lr lt p).toArrow
theorem draw_eq (p q:Term S le a b) :
    draw lr lt p=draw lr lt q ↔ Eqn lr lt p q := by
  rw [draw,draw,arrow_eq,T2 lr lt]
  constructor
  · rintro ⟨e⟩; exact ⟨e.vertex,e.labels,e.wires⟩
  · rintro ⟨e⟩; exact ⟨e.vertex,e.labels,e.wires⟩
theorem onto (x:Arrow S le a b) : ∃p:Term S le a b,draw lr lt p=x := by
  induction x using Quotient.inductionOn with
  | h G =>
    obtain ⟨p,i⟩ := represent lr lt G
    exact ⟨p,(arrow_eq.2 i).symm⟩
def choose (x:Arrow S le a b) : Term S le a b := (onto lr lt x).choose
@[simp] theorem draw_choose (x:Arrow S le a b) : draw lr lt (choose lr lt x)=x :=
  (onto lr lt x).choose_spec
theorem choose_draw (p:Term S le a b) : Eqn lr lt (choose lr lt (draw lr lt p)) p :=
  (draw_eq lr lt _ _).1 (draw_choose lr lt _)
def evaluate (S:Signature A R) : Operations S le (Arrow S le) where
  idn w := draw lr lt (.id w)
  atom r t := draw lr lt (.event r t)
  wait s _ _ h := draw lr lt (.wait s h)
  exch x y := draw lr lt (.exchange x y)
  comp x y := draw lr lt (.seq (choose lr lt x) (choose lr lt y))
  tens x y := draw lr lt (.par (choose lr lt x) (choose lr lt y))
variable {c d : Word A T}
theorem draw_seq (p:Term S le a b) (q:Term S le b c) :
    (evaluate lr lt S).comp (draw lr lt p) (draw lr lt q)=draw lr lt (.seq p q) :=
  (draw_eq lr lt _ _).2 (.seq (choose_draw lr lt p) (choose_draw lr lt q))
theorem draw_par (p:Term S le a b) (q:Term S le c d) :
    (evaluate lr lt S).tens (draw lr lt p) (draw lr lt q)=draw lr lt (.par p q) :=
  (draw_eq lr lt _ _).2 (.par (choose_draw lr lt p) (choose_draw lr lt q))
theorem run_eq (p:Term S le a b) : (evaluate lr lt S).run p=draw lr lt p := by
  induction p with
  | id | wait | event | exchange => rfl
  | seq p q hp hq => rw [Operations.run,hp,hq,draw_seq]
  | par p q hp hq => rw [Operations.run,hp,hq,draw_par]
theorem run_sound {p q:Term S le a b} (e:Eqn lr lt p q) :
    (evaluate lr lt S).run p=(evaluate lr lt S).run q := by
  rw [run_eq,run_eq]; exact (draw_eq lr lt p q).2 e

theorem run_onto (x:Arrow S le a b) : ∃p:Term S le a b,(evaluate lr lt S).run p=x :=
  ⟨_, (run_eq lr lt (choose lr lt x)).trans (draw_choose lr lt x)⟩
theorem laws (S:Signature A R) : (evaluate lr lt S).Laws lr lt where
  assoc f g i := by
    obtain ⟨f,rfl⟩ := run_onto lr lt f
    obtain ⟨g,rfl⟩ := run_onto lr lt g
    obtain ⟨i,rfl⟩ := run_onto lr lt i
    have hEq := run_sound (S:=S) lr lt (.assoc f g i)
    simp only [Operations.run] at hEq
    exact hEq
  left f := by
    obtain ⟨f,rfl⟩ := run_onto lr lt f
    have hEq := run_sound (S:=S) lr lt (.left f)
    simp only [Operations.run] at hEq
    exact hEq
  right f := by
    obtain ⟨f,rfl⟩ := run_onto lr lt f
    have hEq := run_sound (S:=S) lr lt (.right f)
    simp only [Operations.run] at hEq
    exact hEq
  par_assoc f g i := by
    obtain ⟨f,rfl⟩ := run_onto lr lt f
    obtain ⟨g,rfl⟩ := run_onto lr lt g
    obtain ⟨i,rfl⟩ := run_onto lr lt i
    have hEq := run_sound (S:=S) lr lt (.par_assoc f g i)
    simp only [Operations.run_cast,Operations.run] at hEq
    exact hEq
  par_left f := by
    obtain ⟨f,rfl⟩ := run_onto lr lt f
    have hEq := run_sound (S:=S) lr lt (.par_left f)
    simp only [Operations.run] at hEq
    exact hEq
  par_right f := by
    obtain ⟨f,rfl⟩ := run_onto lr lt f
    have hEq := run_sound (S:=S) lr lt (.par_right f)
    simp only [Operations.run_cast,Operations.run] at hEq
    exact hEq
  par_id a b := by
    have hEq := run_sound (S:=S) lr lt (.par_id a b)
    simp only [Operations.run] at hEq
    exact hEq
  interchange f g i j := by
    obtain ⟨f,rfl⟩ := run_onto lr lt f
    obtain ⟨g,rfl⟩ := run_onto lr lt g
    obtain ⟨i,rfl⟩ := run_onto lr lt i
    obtain ⟨j,rfl⟩ := run_onto lr lt j
    have hEq := run_sound (S:=S) lr lt (.interchange f g i j)
    simp only [Operations.run] at hEq
    exact hEq
  natural f g := by
    obtain ⟨f,rfl⟩ := run_onto lr lt f
    obtain ⟨g,rfl⟩ := run_onto lr lt g
    have hEq := run_sound (S:=S) lr lt (.natural f g)
    simp only [Operations.run] at hEq
    exact hEq
  invol a b := by
    have hEq := run_sound (S:=S) lr lt (.invol a b)
    simp only [Operations.run] at hEq
    exact hEq
  unit_left a := by
    have hEq := run_sound (S:=S) lr lt (.unit_left a)
    simp only [Operations.run_cast,Operations.run] at hEq
    exact hEq
  unit_right a := by
    have hEq := run_sound (S:=S) lr lt (.unit_right a)
    simp only [Operations.run_cast,Operations.run] at hEq
    exact hEq
  hex a b c := by
    have hEq := run_sound (S:=S) lr lt (.hex a b c)
    simp only [Operations.run_cast,Operations.run] at hEq
    exact hEq
  W0 a t := by
    have hEq := run_sound (S:=S) lr lt (.W0 a t)
    simp only [Operations.run] at hEq
    exact hEq
  W1 a _ _ _ h k := by
    have hEq := run_sound (S:=S) lr lt (.W1 a h k)
    simp only [Operations.run] at hEq
    exact hEq

variable {K:Word A T → Word A T → Type v}
def extend (V:Operations S le K) {a b} (x:Arrow S le a b) : K a b :=
  V.run (choose lr lt x)
theorem extend_draw (V:Operations S le K) (h:V.Laws lr lt) (p:Term S le a b) :
    extend lr lt V (draw lr lt p)=V.run p := V.sound h (choose_draw lr lt p)
theorem extend_preserves (V:Operations S le K) (h:V.Laws lr lt) :
    Preserves (evaluate lr lt S) V (extend lr lt V) where
  idn w := extend_draw lr lt V h (.id w)
  atom r t := extend_draw lr lt V h (.event r t)
  wait s _ _ u := extend_draw lr lt V h (.wait s u)
  exch w z := extend_draw lr lt V h (.exchange w z)
  comp x y := extend_draw lr lt V h (.seq (choose lr lt x) (choose lr lt y))
  tens x y := extend_draw lr lt V h (.par (choose lr lt x) (choose lr lt y))
/-- Universal extension on literal, non-scheduled finite networks modulo
boundary- and port-preserving isomorphism. The targets have independent
operations and are not assumed to have diagram semantics. -/
theorem unique_extension (V:Operations S le K) (h:V.Laws lr lt) :
    ∃ f:ArrowMap (Arrow S le) K, Preserves (evaluate lr lt S) V f ∧
      ∀ g:ArrowMap (Arrow S le) K, Preserves (evaluate lr lt S) V g → @g=@f := by
  refine ⟨@extend _ _ _ S le lr lt K V, extend_preserves lr lt V h, ?_⟩
  intro g hg
  have ev {a b} (p:Term S le a b) : g (draw lr lt p)=V.run p := by
    induction p with
    | id w => exact hg.idn w
    | event r t => exact hg.atom r t
    | wait s u => exact hg.wait s u
    | exchange x y => exact hg.exch x y
    | seq p q hp hq => rw [←draw_seq,hg.comp,hp,hq]; rfl
    | par p q hp hq => rw [←draw_par,hg.tens,hp,hq]; rfl
  funext a b x
  obtain ⟨p,rfl⟩ := onto lr lt x
  exact (ev p).trans (extend_draw lr lt V h p).symm
end Web
end MST.Wires
