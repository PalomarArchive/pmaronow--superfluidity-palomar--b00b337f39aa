module

public import SFLean.Full.Surgery.IntegrationNodes
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.LNX050
open SFLean.SkeletonB SFLean.Full.Surgery

theorem environmentTransfer (S : SurgeryModel) (henv : S.envMeas = ⊤)
    [SFinite S.skelLaw] : EnvironmentTransferStatement S := by
  intro hM V hV hactive p hrare
  obtain ⟨_, _, _, _, _, _, hμ, _⟩ := hM
  letI := hμ
  have hset (A : Set (Finset S.Cell)) : MeasurableSet A := by rw [henv]; trivial
  have hpres : Prescribed S (S.μ.map V) p := by
    constructor
    · exact (ae_map_iff hV.aemeasurable (hset _)).mpr
        (Filter.Eventually.of_forall hactive)
    · intro F
      rw [Measure.map_apply hV (hset _)]
      exact hrare F
  refine ⟨hpres, Measure.isProbabilityMeasure_map_iff hV.aemeasurable |>.mpr hμ, ?_⟩
  intro f hf
  have hp := Measure.map_prod_map S.μ (S.skelLaw.prod S.skelLaw) hV measurable_id
  simp only [Measure.map_id] at hp
  rw [hp]
  exact (lintegral_map hf (hV.prodMap measurable_id)).symm

end SFLean.Full.W.LNX050
