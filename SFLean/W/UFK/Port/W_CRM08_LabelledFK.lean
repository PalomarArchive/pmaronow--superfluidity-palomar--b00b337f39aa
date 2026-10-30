module

public import SFLean.W.CRM08.LabelledFK
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM_OpenDomain

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CRM08


open MeasureTheory Set
open scoped ENNReal Topology BigOperators

open SFLean.Full.Contrib SFLean.Full.Contrib.CRM SFLean.Full.Thermal.Energy

theorem P_W_CRM08_LabelledFKTransportStatement_holds :
    SFLean.Full.Contrib.UFK.P_Contrib_CRM_LabelledFKTransportStatement := by
  intro hflat hjet hbridge hbounds hfk U hU r j hr
  obtain ⟨hopen, S, J, hS, hJ, hdomain⟩ := hjet hflat U hU r j hr
  have himages : S '' (SFLean.Full.Operators.scalar '' labelledJets U r j) =
      SFLean.Full.Operators.scalar '' BHYP.euclideanFormDomain (Direction j)
        (flatDomain U r j) := by
    rw [← hdomain]
    unfold labelledJets
    simp only [Set.image_image]
    congr 1
    funext u
    exact (hJ u).1.symm
  have hform : ∀ v ∈ labelledJets U r j,
      ∃ w ∈ BHYP.euclideanFormDomain (Direction j) (flatDomain U r j),
        SFLean.Full.Operators.scalar w = S (SFLean.Full.Operators.scalar v) ∧
        BHYP.scalarForm (BHYP.euclideanLaw (Direction j)) (fun _ => 1) (fun _ => 0) w =
          SFLean.Full.Operators.kinetic v := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨J u, hdomain ▸ mem_image_of_mem J hu, (hJ u).1, ?_⟩
    simp only [BHYP.scalarForm, one_mul, zero_mul, integral_zero, add_zero]
    change SFLean.Full.Operators.kinetic (J u) = kinetic u
    exact (hJ u).2
  let : SigmaFinite realLaw := by unfold realLaw; infer_instance
  let : SigmaFinite euclideanLaw := by unfold euclideanLaw; infer_instance
  let : SigmaFinite (configLaw (.container U) j) := by
    unfold configLaw pointLaw
    infer_instance
  apply kernelEnergy_transport (configLaw (.container U) j)
    (BHYP.euclideanLaw (Direction j)) (labelledJets U r j)
    (BHYP.euclideanFormDomain (Direction j) (flatDomain U r j))
    SFLean.Full.Operators.kinetic
    (BHYP.scalarForm (BHYP.euclideanLaw (Direction j)) (fun _ => 1) (fun _ => 0))
    _ _ 0 S himages hform
  · intro t f g hint
    exact kernelPair_transport _ _ (flatten j) (hflat U j) S hS _ _
      (hbridge hbounds U hU r j hr t) f g hint
  · exact hfk.1 j (fun _ => 1) (rates13_unit j)
      (flatDomain U r j) hopen (crm_flat_bounded U hU.1.2.1 r j) (fun _ => 0) measurable_const 0 le_rfl (by simp)

end SFLean.Full.W.UFK
