module

public import SFLean.W.CC01.Adapter.Structure
public import SFLean.W.CC01.Adapter.Dictionary
public import SFLean.Full.Routes.Fix.WindingClosed
public import SFLean.W.RTW073.Selection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical

namespace SFLean.Full.W.CC01.Adapter.Complete
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem route_valid (p : SlabParams) (hK : 20 ≤ p.K.val)
    (B : Set (SFLean.Full.Routes.Cell p.K.val)) (ω : SFLean.Full.Routes.WindingSeed p.K.val)
    (P : List (SFLean.Full.Routes.Cell p.K.val))
    (h : SFLean.Full.Routes.windingRouter p.K.val B ω = some P) : SFLean.Full.Routes.isRoute P := by
  unfold SFLean.Full.Routes.windingRouter at h
  split at h
  · rename_i hp
    have hc := SFLean.Full.Routes.Fix.windingCorrected_holds_v2 p.K.val hK B ω hp
    obtain ⟨Q, hQ, hvalid, _⟩ := SFLean.Full.W.RTW073.WindingSelectionStatement_holds
      p.K.val (by omega) _ hc.1 (by simpa using hc.2.1 0)
    have he : Q = P := Option.some.inj (hQ.symm.trans h)
    exact he ▸ hvalid
  · cases h

attribute [local irreducible] SFLean.Full.Routes.windingRouter SFLean.Full.Routes.isRoute

theorem route_cells (p : SlabParams) (hK : 20 ≤ p.K.val)
    (B : Finset (SFLean.Full.Routes.Cell p.K.val))
    (ω : SFLean.Full.Routes.WindingSeed p.K.val) :
    (((SFLean.Full.Routes.windingRouteMap p.K.val).route B ω).toList.flatMap
      SFLean.Surgery.Route.cells) =
      ((SFLean.Full.Routes.windingRouter p.K.val {v | v ∈ B} ω).toList.flatten).map id := by
  have hB : ({v : SFLean.Full.Routes.Cell p.K.val | v ∈ B} : Set _) = (B : Set _) := by
    ext v
    rfl
  rw [hB]
  have hvalid (P : List (SFLean.Full.Routes.Cell p.K.val))
      (hP : SFLean.Full.Routes.windingRouter p.K.val (B : Set (SFLean.Full.Routes.Cell p.K.val)) ω = some P) :
      SFLean.Full.Routes.isRoute P :=
    route_valid p hK (B : Set (SFLean.Full.Routes.Cell p.K.val)) ω P hP
  have h := SFLean.Full.Routes.typedOutputDictionary p.K.val
    (SFLean.Full.Routes.windingRouter p.K.val (B : Set (SFLean.Full.Routes.Cell p.K.val)) ω) hvalid
  simpa only [SFLean.Full.Routes.windingRouteMap, SFLean.Full.Routes.surgeryRouteMap,
    List.map_id] using h

theorem selected_codes (p : SlabParams) (z : Marked p) (hz : selected p z) (i : Row p) :
    matchingCode p (selectedMap p ⟨z,hz⟩) i.val = (z.1.2.1.val i).val ∧
    pathsCode p (selectedMap p ⟨z,hz⟩) i.val = pathOf p z.1 i := by
  have hr : rowSet p (expose p z) = completedRows p (expose p z) := by
    rw [rowSet, ite_eq_left (legal_selected p z hz), completedRows_expose]
  have hm : matchingCode p (selectedMap p ⟨z,hz⟩) i.val =
      Adapter.readMatching p (Adapter.embedMarked p z) i := by
    simp only [matchingCode, selectedMap, Adapter.embedMarked, Adapter.readMatching,
      dite_eq_left i.isLt]
    change (if i ∈ rowSet p (expose p z) then _ else _) = _
    rw [hr]
    rfl
  have hp : pathsCode p (selectedMap p ⟨z,hz⟩) i.val =
      Adapter.readPath p (Adapter.embedMarked p z) i := by
    simp only [pathsCode, selectedMap, Adapter.embedMarked, Adapter.readPath,
      dite_eq_left i.isLt]
    change (if i ∈ rowSet p (expose p z) then _ else _) = _
    rw [hr]
    rfl
  exact ⟨hm.trans (Adapter.readMatching_embedMarked p z i), hp.trans (Adapter.readPath_embedMarked p z i)⟩

theorem encoding (c : Choices) (hc : PreparedV2 c) (p : SlabParams) (hs : standing p)
    (e : Marked p ≃ᵐ Coordinates p)
    (he : ∀ z (hz : selected p z), e z = selectedMap p ⟨z,hz⟩) :
    EncodingAgreementV2 c p (adapter c p hs e) := by
  have hCt : 0 < c.Ct := by
    obtain ⟨_, _, _, _, _, _, h, _⟩ := hc.1.1.1
    exact h
  have hD : 0 < D p := by have := hs.2.2.2.1; linarith
  have hzm : 0 ≤ zminus p := by unfold zminus; positivity
  have hzp : 0 ≤ zplus p := by
    exact Real.rpow_nonneg (by have ht := p.t.property; positivity) _
  have hη : 0 ≤ c.Ct * D p^(-1/4 : ℝ) := by positivity
  have hηg : 0 ≤ 247^3*p.m*p.M*c.Ct*D p^(-1/4 : ℝ) := by positivity
  dsimp only [EncodingAgreementV2, model, canonicalModel, installConstruction]
  refine ⟨e.measurable, e.symm.measurable, measurable_id, measurable_id,
    measurable_id, measurable_id, measurable_id, measurable_id,
    measurable_family c p hs e, structural c hc p hs e, embed_decode p,
    rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, (fun _ => ⟨rfl,rfl,rfl⟩),
    concrete_geometry p, (fun _ => rfl), ?_, ?_, ?_, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Measure.map_id).symm
  · filter_upwards [(SFLean.Full.W.LTX013.SlabProbabilityStatement_holds p hs).2.2] with z hz
    change (e z).val.1 = expose p z
    rw [he z hz]
    rfl
  · apply Filter.Eventually.of_forall
    intro E
    exact ProbabilityTheory.Kernel.map_apply _ e.measurable E
  · exact (Measure.map_id).symm
  · intro ω
    change SFLean.Full.Routes.winding p.K.val ω = (SFLean.Full.Routes.winding p.K.val ω).map id
    simp
  · intro B ω
    change Finset (SFLean.Full.Routes.Cell p.K.val) at B
    change SFLean.Full.Routes.WindingSeed p.K.val at ω
    exact route_cells p (by have := hs.2.2.1; omega) B ω
  · exact Real.coe_toNNReal _ hzm
  · exact Real.coe_toNNReal _ hzp
  · exact Real.coe_toNNReal _ hη
  · exact Real.coe_toNNReal _ hηg
  · intro E hE
    refine ⟨?_, ?_, ?_⟩
    · exact congrArg (fun s : Finset (Row p) => s.image Fin.val) (rowSet_attained p E hE)
    · exact congrArg (fun s : Finset (Row p) => s.image Fin.val) (slotSet_attained p E hE)
    · intro i hi
      refine ⟨?_, ?_, ?_⟩
      · simp only [adapter, seed, codedAnchor, Equiv.refl_apply, dite_eq_left i.isLt]
      · simp only [adapter, seed, codedGroup, Equiv.refl_apply, dite_eq_left i.isLt]
      · intro j hj
        refine ⟨?_, ?_, ?_⟩
        · simp only [adapter, seed, codedAccess, Equiv.refl_apply,
            dite_eq_left i.isLt, dite_eq_left j.isLt]
        · change codedKernel p hs ((E,i.val),j.val) = (rowKernel p E i j).map (Equiv.refl _)
          rw [codedKernel_apply]
          exact (Measure.map_id).symm
        · simp only [adapter, seed, codedPermitted, Equiv.refl_apply,
            dite_eq_left i.isLt, dite_eq_left j.isLt, Equiv.coe_refl, Set.image_id]
          change permitted p E i j = id '' permitted p E i j
          rw [Set.image_id]
  · intro E hE i k ω η
    simp only [adapter, seed, codedCheck, Equiv.refl_apply,
      dite_eq_left i.isLt, dite_eq_left k.isLt, Set.mem_setOf_eq]
  · intro z hz i
    change matchingCode p (e z) i.val = _ ∧ pathsCode p (e z) i.val = _
    rw [he z hz]
    exact selected_codes p z hz i

theorem pointwise : SFLean.Full.Contrib.CC01.Adapter.PointwiseAdapterStatement := by
  intro c hc p hp
  obtain ⟨e, he⟩ := extension p hp.1.2.1
  exact ⟨adapter c p hp.1 e, encoding c hc p hp.1 e he⟩

end SFLean.Full.W.CC01.Adapter.Complete
