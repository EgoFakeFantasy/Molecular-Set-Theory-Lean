import MSTMath.Wires
namespace MST.Wires
universe u
section Combinators
variable {X Y Z U V A B C D : Type} {L : Type u}
variable {r : L → L → Prop}

/-- The ordered ports carry independently specified labels. -/
def Traces (f : Open X Y A B) (sx : X → L) (ty : Y → L) (sa : A → L) (tb : B → L) :=
  ∀ i, r (Sum.elim sx sa i) (Sum.elim ty tb (f i))

theorem traces_series {f : Open X Y A B} {g : Open Y Z C D}
    {x : X → L} {y : Y → L} {z : Z → L} {a : A → L} {b : B → L}
    {c : C → L} {d : D → L} (tr : ∀ {a b c}, r a b → r b c → r a c)
    (hf : Traces (r:=r) f x y a b) (hg : Traces (r:=r) g y z c d) :
    Traces (r:=r) (series f g) x z (Sum.elim a c) (Sum.elim b d) := by
  intro i
  rcases i with i | i
  · have hh := hf (.inl i)
    rcases hk : f (.inl i) with j | j
    · have h := tr (by simpa [hk] using hh) (hg (.inl j))
      rcases hj : g (.inl j) with v|v <;> simpa [series,shuffle,hk,hj,Equiv.sumAssoc,Equiv.sumComm,Sum.elim] using h
    · simpa [series,shuffle,hk, Equiv.sumAssoc,Equiv.sumComm,Sum.elim] using hh
  · rcases i with i | i
    · have hh := hf (.inr i)
      rcases hk : f (.inr i) with j | j
      · have h := tr (by simpa [hk] using hh) (hg (.inl j))
        rcases hj : g (.inl j) with v|v <;> simpa [series,shuffle,hk,hj,Equiv.sumAssoc,Equiv.sumComm,Sum.elim] using h
      · simpa [series,shuffle,hk, Equiv.sumAssoc,Equiv.sumComm,Sum.elim] using hh
    · have h := hg (.inr i)
      rcases hk : g (.inr i) with j | j <;> simpa [series,shuffle,hk,Equiv.sumAssoc,Equiv.sumComm,Sum.elim] using h

theorem traces_parallel {f : Open X Y A B} {g : Open U V C D}
    {x : X → L} {y : Y → L} {u : U → L} {v : V → L} {a : A → L} {b : B → L}
    {c : C → L} {d : D → L} (hf : Traces (r:=r) f x y a b) (hg : Traces (r:=r) g u v c d) :
    Traces (r:=r) (parallel f g) (Sum.elim x u) (Sum.elim y v) (Sum.elim a c) (Sum.elim b d) := by
  intro i
  rcases i with (i|i)|(i|i)
  · have h := hf (.inl i)
    rcases hk : f (.inl i) with j|j <;> simpa [parallel,Equiv.sumSumSumComm,hk] using h
  · have h := hg (.inl i)
    rcases hk : g (.inl i) with j|j <;> simpa [parallel,Equiv.sumSumSumComm,hk] using h
  · have h := hf (.inr i)
    rcases hk : f (.inr i) with j|j <;> simpa [parallel,Equiv.sumSumSumComm,hk] using h
  · have h := hg (.inr i)
    rcases hk : g (.inr i) with j|j <;> simpa [parallel,Equiv.sumSumSumComm,hk] using h

theorem traces_lift {X' Y' A' B' : Type} {f : Open X Y A B}
    {x : X → L} {y : Y → L} {a : A → L} {b : B → L} (h : Traces (r:=r) f x y a b)
    (j : X' ≃ X) (k : Y ≃ Y') (i : A' ≃ A) (l : B ≃ B') :
    Traces (r:=r) (liftPorts f j k i l) (x ∘ j) (y ∘ k.symm) (a ∘ i) (b ∘ l.symm) := by
  intro t
  cases t with
  | inl u =>
    have H := h (.inl (j u))
    rcases he : f (.inl (j u)) with v|v <;> simpa [liftPorts,he] using H
  | inr u =>
    have H := h (.inr (i u))
    rcases he : f (.inr (i u)) with v|v <;> simpa [liftPorts,he] using H
end Combinators
section Language
open MST.Diagrams
variable {A R T : Type u} {sig : Ports.Signature A R} {le : T → T → Prop}
local notation "D" => Term sig le
def depth {a b} : D a b → Nat
  | .event .. => 2
  | .id .. | .wait .. | .exchange .. => 1
  | .par x y => max (depth x) (depth y)
  | .seq x y => depth x + depth y

def rank {a b} (p : D a b) (l : Nat) : Occ p → Nat := match p with
  | .id .. | .wait .. | .exchange .. => fun e => nomatch e
  | .event .. => fun _ => l+1
  | .par x y => Sum.elim (rank x l) (rank y l)
  | .seq x y => Sum.elim (rank x l) (rank y (l+depth x))

def markEnd (w : List (A × T)) (l : Nat) (i : endPos w) := (w.get i,l)
def markSlot (ar : R → List A) {a b} (p : D a b) (l : Nat) (i : Slots ar p) :=
  (((ar (tag p i.1).1)[i.2], (tag p i.1).2),rank p l i.1)
def Compatible (le : T → T → Prop) (x y : (A × T) × Nat) : Prop :=
  x.1.1=y.1.1 ∧ le x.1.2 y.1.2 ∧ x.2<y.2

@[simp] theorem mark_split (a b : List (A × T)) (l : Nat) :
    Sum.elim (markEnd a l) (markEnd b l) ∘ splitPos a b = markEnd (a++b) l := by
  funext i; obtain ⟨j,rfl⟩ := (splitPos a b).symm.surjective i
  rw [Function.comp_apply,Equiv.apply_symm_apply]
  rcases j with j|j
  · change (a[j.val],l) = ((a++b)[j.val]'(by simp; omega),l)
    rw [List.getElem_append_left j.isLt]
  · change (b[j.val],l) = ((a++b)[a.length+j.val]'(by simp),l)
    rw [List.getElem_append_right (by omega)]; simp

@[simp] theorem mark_seq (ar : R → List A) {a b c} (x : D a b) (y : D b c) (l : Nat) :
    Sum.elim (markSlot ar x l) (markSlot ar y (l+depth x)) ∘ seqSplit x y ar = markSlot ar (.seq x y) l := by
  funext ⟨e,i⟩; cases e <;> rfl
@[simp] theorem mark_par (ar : R → List A) {a b c d} (x : D a b) (y : D c d) (l : Nat) :
    Sum.elim (markSlot ar x l) (markSlot ar y l) ∘ tensorSplit x y ar = markSlot ar (.par x y) l := by
  funext ⟨e,i⟩; cases e <;> rfl

theorem well_wired (lr : ∀ t, le t t) (lt : ∀ {t u v}, le t u → le u v → le t v)
    {a b} (p : D a b) (l h : Nat) (hn : l+depth p ≤ h) :
    Traces (r:=Compatible le) (interpret p) (markEnd a l) (markEnd b h)
      (markSlot sig.outputs p l) (markSlot sig.inputs p l) := by
  induction p generalizing l h with
  | seq x y ix iy =>
    have tie := traces_series (r:=Compatible le)
      (fun a b => ⟨a.1.trans b.1,lt a.2.1 b.2.1,Nat.lt_trans a.2.2 b.2.2⟩)
      (ix l (l+depth x) (Nat.le_refl _)) (iy (l+depth x) h (by simpa [depth,Nat.add_assoc] using hn))
    simpa [interpret] using traces_lift tie (Equiv.refl _) (Equiv.refl _)
      (seqSplit x y _) (seqSplit x y _).symm
  | par x y ix iy =>
    have la : l+depth x ≤ h := Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left ..) l) hn
    have lb : l+depth y ≤ h := Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right ..) l) hn
    have tie := traces_parallel (ix l h la) (iy l h lb)
    simpa [interpret] using traces_lift tie (splitPos ..) (splitPos ..).symm
      (tensorSplit x y _) (tensorSplit x y _).symm
  | id a =>
    intro i; rcases i with i|⟨e,_⟩
    · exact ⟨rfl,lr _,hn⟩
    · exact nomatch e
  | wait a wt =>
    intro i; rcases i with i|⟨e,_⟩
    · have hi : i.val=0 := by have := i.isLt; change i.val < 1 at this; omega
      have he : i=⟨0,Nat.zero_lt_succ _⟩ := Fin.ext hi
      subst i; exact ⟨rfl,wt,hn⟩
    · exact nomatch e
  | exchange a b =>
    intro i; rcases i with i|⟨e,_⟩
    · obtain ⟨j,rfl⟩ := (splitPos a b).symm.surjective i
      change Compatible le (markEnd (a++b) l _) (markEnd (b++a) h ((splitPos b a).symm ((Equiv.sumComm _ _) ((splitPos a b) _))))
      simp only [Equiv.refl_apply, Equiv.apply_symm_apply]
      have e1 := congrFun (mark_split a b l).symm ((splitPos a b).symm j)
      have e2 := congrFun (mark_split b a h).symm ((splitPos b a).symm ((Equiv.sumComm _ _) j))
      simp only [Function.comp_apply,Equiv.apply_symm_apply] at e1 e2
      rw [e1,e2]; cases j <;> exact ⟨rfl,lr _,hn⟩
    · exact nomatch e
  | event r t =>
    intro i; rcases i with i|⟨e,i⟩
    · have hi : i.val < (sig.inputs r).length := by simpa [atDate] using i.isLt
      have hij : i.val < ((sig.inputs r).map (fun a => (a,t))).length := i.isLt
      change ((sig.inputs r).map (fun a => (a,t)))[i.val].1 = (sig.inputs r)[i.val] ∧
        le (((sig.inputs r).map (fun a => (a,t)))[i.val].2) t ∧ l < l+1
      simp [lr]
    · cases e
      change (sig.outputs r)[i] = (((sig.outputs r).map (fun a => (a,t)))[i.val]'(by rw [List.length_map]; exact i.isLt)).1 ∧
        le t (((sig.outputs r).map (fun a => (a,t)))[i.val]'(by rw [List.length_map]; exact i.isLt)).2 ∧ l+1<h
      simp [lr]; change l+2≤h at hn; omega

end Language
end MST.Wires
