import MST.Population
namespace MST.FiniteSemantics
variable {World : Type u} {Sentence : Type v}
def Models (sat : World → Sentence → Prop) (w : World) (Γ : Sentence → Prop) : Prop :=
  ∀ f, Γ f → sat w f
def Entails (ws : List World) (sat : World → Sentence → Prop) (Γ : Sentence → Prop) (φ : Sentence) :=
  ∀ w ∈ ws, Models sat w Γ → sat w φ
theorem finite_support (ws : List World) (sat : World → Sentence → Prop) (Γ : Sentence → Prop) (φ : Sentence)
    (h : Entails ws sat Γ φ) :
    ∃ l : List Sentence, (∀ f ∈ l, Γ f) ∧ Entails ws sat (fun f => f ∈ l) φ := by
  classical
  induction ws with
  | nil => exact ⟨[],by simp,by intro w hw; simp at hw⟩
  | cons w ws ih =>
    obtain ⟨l,hl,good⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    by_cases hφ : sat w φ
    · refine ⟨l,hl,?_⟩
      intro v hv hvM
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hφ
      · exact good _ hv hvM
    · have ex : ∃ f, Γ f ∧ ¬sat w f := by
        apply Classical.byContradiction; intro n
        exact hφ (h w (List.mem_cons_self ..) (fun f hf => Classical.byContradiction (fun hn => n ⟨f,hf,hn⟩)))
      obtain ⟨a,ha,bad⟩ := ex
      refine ⟨a::l,?_,?_⟩
      · intro f hf; rcases List.mem_cons.1 hf with rfl|hf; exact ha; exact hl f hf
      · intro v hv hm
        rcases List.mem_cons.1 hv with rfl|hv
        · exact False.elim (bad (hm _ (List.mem_cons_self ..)))
        · exact good _ hv (fun f hf => hm f (List.mem_cons_of_mem _ hf))
/-- Fixed finite list of actual admissible candidates; the set of premises need not be decidable. -/
theorem compact (ws : List World) (sat : World → Sentence → Prop) (Γ : Sentence → Prop)
    (h : ∀ l : List Sentence, (∀ f ∈ l, Γ f) → ∃ w ∈ ws, ∀ f ∈ l, sat w f) :
    ∃ w ∈ ws, Models sat w Γ := by
  classical
  apply Classical.byContradiction; intro bad
  have h' : ∀ w ∈ ws, ∃ f, Γ f ∧ ¬ sat w f := by
    intro w hw; apply Classical.byContradiction; intro n
    exact bad ⟨w,hw,fun f hf => Classical.byContradiction (fun hn => n ⟨f,hf,hn⟩)⟩
  have inList : ∀ l : List World, (∀ w ∈ l, ∃ f, Γ f ∧ ¬sat w f) →
      ∃ s : List Sentence, (∀ f ∈ s, Γ f) ∧ ∀ w ∈ l, ∃ f ∈ s, ¬sat w f := by
    intro l; induction l with
    | nil => exact fun _ => ⟨[],by simp,by simp⟩
    | cons v l ih =>
      intro hyp
      obtain ⟨a,ha,hn⟩ := hyp v (by simp)
      obtain ⟨s,hs,hh⟩ := ih (fun w hw => hyp w (List.mem_cons_of_mem _ hw))
      refine ⟨a::s,?_,?_⟩
      · intro f hf; rcases List.mem_cons.1 hf with rfl|hf; exact ha; exact hs f hf
      · intro w hw; rcases List.mem_cons.1 hw with rfl|hw
        · exact ⟨a,by simp,hn⟩
        · obtain ⟨f,hf,hn⟩ := hh w hw; exact ⟨f,List.mem_cons_of_mem _ hf,hn⟩
  obtain ⟨s,hs,hf⟩ := inList ws h'
  obtain ⟨w,hw,hm⟩ := h s hs
  obtain ⟨f,fs,nn⟩ := hf w hw; exact nn (hm f fs)
/-- A single common actual finite state of capacity n; lower-bound requests. -/
theorem size_finitely_sat (l : List Nat) : ∃ n, 0 < n ∧ ∀ k ∈ l, k ≤ n := by
  induction l with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons k l ih =>
    obtain ⟨n,hn,hh⟩ := ih
    refine ⟨max k n,by omega,?_⟩
    intro x hx; rcases List.mem_cons.1 hx with rfl|hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (hh x hx) (Nat.le_max_right ..)
theorem size_not_sat : ¬ ∃ n : Nat, ∀ k : Nat, k ≤ n := by
  rintro ⟨n,h⟩; have := h (n+1); omega
/-- Satisfying all requests on the *same* path cannot be replaced by choosing
a fresh path per premise. Path is initially false and may switch once to true. -/
structure Path where
  atTime : Nat → Bool
  first : atTime 0 = false
  persists : ∀ n, atTime n = true → atTime (n+1) = true
inductive Request | eventually | notAt (n : Nat)
def satisfies (p : Path) : Request → Prop
  | .eventually => ∃ n, p.atTime n = true
  | .notAt n => p.atTime n = false
def switchAt (m : Nat) : Path where
  atTime n := decide (n > m)
  first := by simp
  persists := by intro n h; simp_all; omega
theorem path_finitely_sat (l : List Request) : ∃ p, ∀ f ∈ l, satisfies p f := by
  let ticks := l.map fun f => match f with | .eventually => 0 | .notAt n => n
  obtain ⟨n,_,hn⟩ := size_finitely_sat ticks
  refine ⟨switchAt n,?_⟩
  intro f hf; cases f with
  | eventually => exact ⟨n+1,by simp [switchAt]⟩
  | notAt k =>
    have hk : k ∈ ticks := List.mem_map.2 ⟨.notAt k,hf,rfl⟩
    have := hn k hk
    simp [satisfies,switchAt,show ¬k > n by omega]
theorem path_not_sat : ¬ ∃ p, ∀ f, satisfies p f := by
  rintro ⟨p,h⟩; obtain ⟨n,hn⟩ := h .eventually
  have h' := h (.notAt n)
  change p.atTime n = false at h'
  exact Bool.noConfusion (hn.symm.trans h')
end MST.FiniteSemantics
