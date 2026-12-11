import MST.Population
namespace MST.Loop
abbrev F := Bool → Bool
abbrev R := Bool → F
abbrev G := F → R
def beta (g : F) : R := fun b => if b then fun x => !(g x) else g
def gamma (r : R) : F := r false
theorem retract (f : F) : gamma (beta f) = f := rfl
theorem beta_injective {f g : F} (e : beta f = beta g) : f = g :=
  congrArg gamma e
theorem gamma_onto (f : F) : ∃ r, gamma r = f := ⟨beta f,rfl⟩
theorem proper : ¬ ∀ r, beta (gamma r) = r := by
  intro e; have h := congrFun (congrFun (e (fun _ _ => false)) true) true; contradiction
theorem nonconstant_beta : beta id ≠ beta Bool.not := by
  intro e; exact Bool.noConfusion (congrFun (beta_injective e) true)
theorem nonconstant_gamma : gamma (beta id) ≠ gamma (beta Bool.not) := by
  intro e; exact Bool.noConfusion (congrFun e true)
def phi := beta id
theorem loop_closes : gamma phi = id ∧ beta id = phi := ⟨rfl,rfl⟩
end MST.Loop
