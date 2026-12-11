import MST.ForgetTime
import MSTMath.GraphUniversal
import MSTMath.Delays

/-! A lift of every unclocked history to a common positive time interval.
The two parallel subterms get disjoint subintervals, using only idle wires
to reconcile their outer boundaries. Thus even unrelated events and
nullary events get pairwise different dates. -/
noncomputable section
namespace MST.Diagrams.Timeless
open MST.Wires MST.Diagrams.Free
variable {A R : Type} {S : Ports.Signature A R}
variable {a b c d : Word A ℝ}
local notation "D" => Term S (· ≤ · : ℝ → ℝ → Prop)
local notation "𝟙" => Box.one (S:=S) (lr:=rr) (lt:=tt)
local notation "W" => Word A Tick
local infixr:55 " ≫ " => Box.seq
local infixr:65 " ⊗ " => Box.par

def keys (w : W) := w.map Prod.fst
abbrev stamped (x : ℝ) (w : W) := atDate x (keys w)

@[simp] theorem bare_stamped (x : ℝ) (w : W) : bare (stamped x w) = w := by
  induction w with
  | nil => rfl
  | cons p w h => exact congrArg (p::·) h

@[simp] theorem stamp_append (x : ℝ) (v w : W) :
    stamped x (v ++ w) = stamped x v ++ stamped x w := by
  simp only [stamped,atDate,keys,List.map_append]

@[simp] theorem stamp_type (x : ℝ) (t : Tick) (l : List A) :
    stamped x (atDate t l) = atDate x l := by
  simp [stamped,keys,atDate,Function.comp_def]

def dates : {a b : Word A ℝ} → D a b → List ℝ
  | _, _, .id _ | _, _, .wait .. | _, _, .exchange .. => []
  | _, _, .event _ t => [t]
  | _, _, .seq p q | _, _, .par p q => dates p ++ dates q

theorem dates_change (l : a=c) (r : b=d) (p : D a b) :
    dates (changeEnds l r p) = dates p := by cases l; cases r; rfl

theorem dates_hold {x y : ℝ} (h : x ≤ y) (l : List A) :
    dates (hold (S:=S) h l) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

theorem dates_mem (p : D a b) (i : Occ p) : (tag p i).2 ∈ dates p := by
  induction p with
  | id | wait | exchange => exact PEmpty.elim i
  | event => exact List.Mem.head _
  | seq _ _ f g | par _ _ f g =>
    rcases i with i | j
    · exact List.mem_append.2 (Or.inl (f i))
    · exact List.mem_append.2 (Or.inr (g j))

theorem dates_inj (p : D a b) (h : (dates p).Nodup) :
    Function.Injective (fun i => (tag p i).2) := by
  induction p with
  | id | wait | exchange => exact fun i => PEmpty.elim i
  | event => intro i j _; cases i; cases j; rfl
  | seq p q f g | par p q f g =>
    intro i j e
    obtain ⟨hl,hr,dis⟩ := List.nodup_append.1 h
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (f hl e)
    · have k := dates_mem p i
      change (tag p i).2 = (tag q j).2 at e
      exact (dis _ k _ (dates_mem q j) e).elim
    · have k := dates_mem q i
      change (tag q i).2 = (tag p j).2 at e
      exact (dis _ (dates_mem p j) _ k e.symm).elim
    · exact congrArg Sum.inr (g hr e)

def Fits (x y : ℝ) (l : List ℝ) : Prop :=
    l.Nodup ∧ ∀ z ∈ l, x < z ∧ z < y

theorem combine {x y z : ℝ} (h : x<y) (k : y<z) {p q : List ℝ}
    (l : Fits x y p) (r : Fits y z q) : Fits x z (p++q) := by
  refine ⟨List.nodup_append.2 ⟨l.1,r.1,?_⟩,?_⟩
  · intro a i b j e
    subst b
    exact (l.2 a i).2.not_ge (r.2 a j).1.le
  · intro a i
    rcases List.mem_append.1 i with t|t
    · exact ⟨(l.2 a t).1,(l.2 a t).2.trans k⟩
    · exact ⟨h.trans (r.2 a t).1,(r.2 a t).2⟩
theorem strip_idle {x y : ℝ} (h : x ≤ y) (w : W) :
    strip (hold (S:=S) h (keys w)) = 𝟙 w := by
  rw [strip_hold]
  exact congrArg _ ((bare_date x (keys w)).symm.trans (bare_stamped x w))

theorem strip_targets {v w : W} {x y : ℝ}
    (p : D (stamped x v) (stamped y w)) :
    (strip p).src=v ∧ (strip p).dst=w :=
  ⟨(ends p).1.trans (bare_stamped _ _),(ends p).2.trans (bare_stamped _ _)⟩

theorem retime {v w : W} (p : Term S trivialClock v w) (x y : ℝ) (h : x<y) :
    ∃ q : D (stamped x v) (stamped y w), strip q = strip p ∧ Fits x y (dates q) := by
  induction p generalizing x y with
  | id w =>
    refine ⟨hold h.le (keys w),?_,?_⟩
    · rw [strip_idle,strip,bare_unit]
    · rw [dates_hold]; simp [Fits]
  | wait s _ =>
    exact ⟨.wait s h.le,rfl,by simp [dates,Fits]⟩
  | event r t =>
    obtain ⟨z,l,k⟩ := exists_between h
    refine ⟨changeEnds (stamp_type x t _).symm (stamp_type y t _).symm
      (single r l.le k.le),?_,?_⟩
    · rw [strip_change,strip_single]; rfl
    · rw [dates_change,single,dates,dates_hold,dates,dates_hold,dates]
      simp [Fits,l,k]
  | exchange v w =>
    have l := stamp_append x v w
    have r := stamp_append x w v
    let q : D (stamped x (v++w)) (stamped x (w++v)) :=
      changeEnds l.symm r.symm (.exchange _ _)
    refine ⟨.seq q (hold h.le (keys (w++v))),?_,?_⟩
    · rw [strip,strip,strip_idle,Box.right (strip_targets q).2]
      unfold q
      rw [strip_change,strip,bare_stamped,bare_stamped,bare_unit,bare_unit]
    · rw [dates,dates_hold]; unfold q; rw [dates_change,dates]; simp [Fits]
  | seq _ _ f g =>
    obtain ⟨z,l,k⟩ := exists_between h
    obtain ⟨p,eqp,tp⟩ := f x z l
    obtain ⟨q,eqq,tq⟩ := g z y k
    exact ⟨.seq p q,by rw [strip,eqp,eqq]; rfl,combine l k tp tq⟩
  | @par a b c d _ _ f g =>
    obtain ⟨z,l,k⟩ := exists_between h
    obtain ⟨p,eqp,tp⟩ := f x z l
    obtain ⟨q,eqq,tq⟩ := g z y k
    refine ⟨changeEnds (stamp_append x a c).symm (stamp_append y b d).symm
      (.par (.seq p (hold k.le (keys b))) (.seq (hold l.le (keys c)) q)),?_,?_⟩
    · rw [strip_change,strip,strip,strip,strip,strip_idle,strip_idle,
        Box.right (strip_targets p).2,Box.left (strip_targets q).1.symm,eqp,eqq]
    · rw [dates_change,dates,dates,dates,dates_hold,dates_hold,List.append_nil,List.nil_append]
      exact combine l k tp tq

/-- Starting from a physical unclocked graph, obtain a common-boundary
history and prove *in the one-point-clock quotient* that it has the given
graph as its image. The strict inequalities and injectivity are properties
of the actual occurrences, not of a suggested schedule. -/
theorem lift_web {v w : W} (G : Web.Arrow S trivialClock v w) (x y : ℝ) (h : x<y) :
    ∃ (p : Term S trivialClock v w) (q : D (stamped x v) (stamped y w)),
      Web.draw rr tt p=G ∧
      Box.wrap (erase (quote S le_refl (@le_trans ℝ _) q)) = Box.wrap (quote S rr tt p) ∧
      (∀ i : Occ q, x < (tag q i).2 ∧ (tag q i).2 < y) ∧
      Function.Injective (fun i => (tag q i).2) := by
  obtain ⟨p,hp⟩ := Web.onto rr tt G
  obtain ⟨q,hq,tq⟩ := retime p x y h
  exact ⟨p,q,hp,(erase_quote _).trans (hq.trans (strip_unit _)),
    fun i => tq.2 _ (dates_mem q i),dates_inj q tq.1⟩

/-- With no primitive events at all, the only possible open wire is a
direct one. Reversed prescribed boundary times obstruct lifting. -/
def emptySig : Ports.Signature Unit Empty := ⟨Empty.elim,Empty.elim⟩

theorem wrong_way {x y : ℝ} (h : y<x) :
    IsEmpty (Web.Arrow emptySig (· ≤ ·) [((),x)] [((),y)]) := by
  constructor
  intro p
  induction p using Quotient.inductionOn with
  | h G =>
    have b := G.net.clock (.inl (0:Fin 1))
    cases e : G.net.wire (.inl (0:Fin 1)) with
    | inl i =>
      rw [e] at b
      have hi : i = (0:Fin 1) := @Subsingleton.elim (Fin 1) _ _ _
      rw [hi] at b
      exact h.not_ge b
    | inr i => exact nomatch (G.label i.1).1

theorem asynchronous_failure {x y : ℝ} (h : y<x) :
    IsEmpty (Web.Arrow emptySig (· ≤ ·) [((),x)] [((),y)]) ∧
      Nonempty (Web.Arrow emptySig trivialClock (bare [((),x)]) (bare [((),y)])) :=
  ⟨wrong_way h,⟨Web.draw rr tt (.id _)⟩⟩
end MST.Diagrams.Timeless
end
