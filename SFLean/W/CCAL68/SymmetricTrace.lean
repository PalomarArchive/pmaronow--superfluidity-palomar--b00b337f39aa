module

public import SFLean.Full.Contrib.CCAL68.Rows
public import SFLean.W.CCAL68.GramTrace
public import SFLean.W.CCAL68.Sectors
public import SFLean.W.CCAL68.SpectralTrace

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL68
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW018
open SFLean.Full.Contrib.CCAL68

/-- The exact CCAL leaf, conditional on three separate native analytic jobs. -/
theorem SymmetricTraceStatement_of_residuals
    (hspec : SymmetricSpectralRestrictionStatement)
    (hrows : LabelledHalfRowsStatement)
    (haction : ProjectedHalfRowActionStatement) :
    SFLean.Full.Contrib.CCAL.SymmetricTraceStatement := by
  intro p h hp hr j W hW
  by_cases hj : j = 0
  · subst j
    exact symmetricTrace_vacuum p h hp hr W hW
  have hjpos : 0 < j := Nat.pos_of_ne_zero hj
  obtain ⟨f, hf, hrep, hgram⟩ := hrows p h hp hr j hjpos W hW
  have htrace := permutation_gram_trace p.geometry j f hf
    (fun π X => splitKernel p.geometry h (radius p) j W p.T⁻¹ X (fun i => X (π i)))
    (fun π => by
      filter_upwards [hgram π] with X hX
      exact hX.2)
  rw [htrace]
  obtain ⟨hcarrier, hcoeff⟩ := haction p h hp hr j hjpos W hW f hrep
  by_cases hn : nonzeroSector p.geometry (radius p) j
  · obtain ⟨E, v, hE, hv, hs, he⟩ := hspec p h hp hr j hjpos hn W hW
    exact (projected_row_trace p hp.2.2.2.1 j hj W hW E v hE hv hs he
      (fun X => symmetrizeScalar p.geometry j (f X)) hcarrier
      (fun k => hcoeff (E k) (v k) (he k))).symm
  · rw [partition_empty_sector p j hj hn W]
    symm
    calc
      _ = ∫⁻ _ : Config j, (0 : ℝ≥0∞) ∂configLaw p.geometry j := by
        apply lintegral_congr_ae
        filter_upwards [hcarrier] with X hX
        rw [carrier_zero_of_empty_sector _ _ _ hn] at hX
        simp only [mem_singleton_iff] at hX
        simp [hX]
      _ = 0 := by simp

end SFLean.Full.W.CCAL68
