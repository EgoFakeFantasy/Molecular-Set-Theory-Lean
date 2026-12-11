import MSTMath.PhysicalFrontier
namespace MST.Ports.Frame.Network
open MST.Diagrams MST.Wires
noncomputable section
universe u
variable {A R T : Type u} {F : Frame A R T} {le : T → T → Prop} (G : F.Graph le)
/-- Ordered records with a globally distinct color for each original wire. -/
def mark (v : F.E) : Mark R T F.Src := ⟨F.tag v,F.atTime v,inLabels G v,outLabels F v⟩
def below (F : Frame A R T) (k : Nat) : Finset F.E := Finset.univ.filter (fun i=>i.val<k)
def earlierMarks (k : Nat) : Bag R T F.Src := (below F k).val.map (mark G)
theorem earlierMarks_zero : earlierMarks G 0=0 := by simp [earlierMarks,below]
theorem earlierMarks_succ (v:F.E) : earlierMarks G (v.val+1) = earlierMarks G v.val + {mark G v} := by
  classical
  have e : below F (v.val+1) = insert v (below F v.val) := by
    ext i; simp [below,Fin.ext_iff]; omega
  rw [earlierMarks,e,Finset.insert_val_of_notMem (by simp [below]),Multiset.map_cons]
  rw [add_comm]; rfl
theorem earlierMarks_all : earlierMarks G F.events=bagOf (mark G) := by
  have h : below F F.events=Finset.univ := by ext i; simp [below]
  rw [earlierMarks,h]; rfl

theorem typed_start : (startLabels F).map sourceName=F.ins := by
  rw [startLabels,List.map_ofFn]
  change List.ofFn (fun i : Fin F.ins.length => (F.ins[i].1,F.ins[i].2)) = _
  exact List.ofFn_getElem
theorem typed_final : (endLabels G).map (endName G)=F.outs := by
  rw [endLabels,List.map_ofFn]
  convert (List.ofFn_getElem (xs:=F.outs)) using 1
  apply congrArg List.ofFn; funext i
  simp [endName,G.wire.rightInv,snkSort,snkTime]
theorem typed_inputs (v:F.E) : (inLabels G v).map (endName G)=atDate (F.atTime v) (F.sig.inputs (F.tag v)) := by
  rw [inLabels,List.map_ofFn,atDate]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [endName,G.wire.rightInv,snkSort,snkTime]
theorem typed_outputs (v:F.E) : (outLabels F v).map sourceName=atDate (F.atTime v) (F.sig.outputs (F.tag v)) := by
  rw [outLabels,List.map_ofFn,atDate]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [Function.comp_def,sourceName,srcSort,srcTime]
theorem waits (xs:List F.Src) :
    Builds F.sig le (xs.map sourceName) (xs.map (endName G)) xs xs 0 :=
  Builds.waiting sourceName (endName G) xs (fun i _ => ⟨G.species i,G.timed i⟩)

theorem atomic (v:F.E) : Builds F.sig le ((inLabels G v).map sourceName)
    ((outLabels F v).map sourceName) (inLabels G v) (outLabels F v) {mark G v} := by
  have evt : Builds F.sig le (atDate (F.atTime v) (F.sig.inputs (F.tag v))) (atDate (F.atTime v) (F.sig.outputs (F.tag v)))
      (inLabels G v) (outLabels F v) {mark G v} :=
    ⟨.event (F.tag v) (F.atTime v),List.length_ofFn,List.length_ofFn,rfl⟩
  have k := (waits G (inLabels G v)).seq (evt.cast (typed_inputs G v).symm (typed_outputs (F:=F) v).symm)
  simpa using k
theorem advance (v:F.E) : Builds F.sig le ((front G v.val).map sourceName)
    ((front G (v.val+1)).map sourceName) (front G v.val) (front G (v.val+1)) {mark G v} := by
  have m := (atomic G v).par (Builds.same (le:=le) (sig:=F.sig) ((along G v.val).map sourceName)
    (along G v.val) (List.length_map ..).symm)
  have z := (Builds.permute (le:=le) (sig:=F.sig) sourceName (enter G v)).seq
    (m.cast (List.map_append ..).symm (List.map_append ..).symm)
  simpa using z.seq (Builds.permute sourceName (leave G v))
theorem partialBuild (k : Nat) (hk : k≤F.events) :
    Builds F.sig le F.ins ((front G k).map sourceName) (startLabels F) (front G k) (earlierMarks G k) := by
  induction k with
  | zero =>
    rw [earlierMarks_zero]
    exact (Builds.permute sourceName (start_perm G)).cast typed_start rfl
  | succ k ih =>
    let v : F.E := ⟨k,hk⟩
    rw [show k+1=v.val+1 from rfl,earlierMarks_succ]
    exact (ih (by omega)).seq (advance G v)
/-- Replay all events, including isolated scalar vertices; end by waiting each
surviving wire to its real boundary date. -/
theorem represents : Builds F.sig le F.ins F.outs (startLabels F) (endLabels G) (bagOf (mark G)) := by
  have r := (partialBuild G F.events (Nat.le_refl _)).seq (Builds.permute sourceName (end_perm G))
  have s := r.seq ((waits G (endLabels G)).cast rfl (typed_final G))
  simpa [earlierMarks_all] using s
end
end MST.Ports.Frame.Network
