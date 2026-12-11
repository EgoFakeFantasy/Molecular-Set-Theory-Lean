import MSTMath.GraphSoundness
namespace MST.Diagrams.Regression
universe u
variable {A R T : Type u} {S : Ports.Signature A R} {le : T→T→Prop}
variable (rr : ∀ t,le t t) (tt : ∀ {a b c},le a b→le b c→le a c)
variable {a b c d : Word A T}
/-- Independent operations, in particular distinct events, may change serial order. -/
theorem independent_swap (f : Term S le a b) (g : Term S le c d) :
    Eqn rr tt (.seq (.par f (.id c)) (.par (.id b) g))
              (.seq (.par (.id a) g) (.par f (.id d))) := by
  exact (Eqn.interchange ..).trans ((Eqn.par (.right f) (.left g)).trans
    ((Eqn.par (.left f) (.right g)).sym.trans (Eqn.interchange ..).sym))
/-- Subdividing one wait neither creates a vertex nor changes equational meaning. -/
theorem wait_subdivision (a : A) {x y z : T} (u : le x y) (v : le y z) :
    Eqn (sig:=S) rr tt (.seq (.wait a u) (.wait a v)) (.wait a (tt u v)) :=
  .W1 a u v

def orderedBinary : Ports.Signature Unit Unit := ⟨fun _=>[(),()],fun _=>[]⟩
abbrev node := Term.event (sig:=orderedBinary) (le:=fun (_ _ : Unit)=>True) () ()
abbrev reversedNode := Term.seq (Term.exchange [((),())] [((),())]) node
/-- Two identical input *sorts* do not confer an input-symmetry law. -/
theorem ordered_ports : ¬Eqn (fun _ => True.intro) (fun _ _ => True.intro) node reversedNode := by
  intro h
  let m : Mark Unit Unit Bool := ⟨(),(),[true,false],[]⟩
  have ok : traceTest reversedNode [false,true] [] {m} :=
    ⟨[true,false],0,{m},⟨[false],[true],rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,(zero_add _).symm⟩
  have hn : traceTest node [false,true] [] {m} :=
    Eq.mpr (congrFun (congrFun (congrFun (test_invariant (X:=Bool) h) [false,true]) []) {m}) ok
  have eq := congrArg Mark.ins (Multiset.singleton_inj.mp hn.2.2)
  exact Bool.noConfusion (List.cons.inj eq).1
end MST.Diagrams.Regression
