module

public import SFLean.Full.Contrib.DEDUP16.Ensembles
public import SFLean.W.AFD26.CovarianceDomain
public import SFLean.W.THW051.TorusOrbital

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.DEDUP16

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.DEDUP16 SFLean.Full.W.AFD26

/-- Coefficient one third suffices for entropy on every valid physical geometry. -/
theorem finiteEntropy_of_kineticEntropy
    (hke : SFLean.Full.Contrib.AFD.KineticEntropyStatement)
    {g : Geometry} (hg : geometryValid g) {r : ℝ} {O : Set Point}
    {i : ℕ} {τ : State g i} (hτ : stateValid r O τ) (hk : finiteKinetic τ) :
    finiteEntropy τ := by
  obtain ⟨C, _, hC⟩ := hke
  have hfinite : pointLaw g (physicalRegion g ∩ univ) ≠ ⊤ := by
    simpa only [inter_univ] using (SFLean.Full.W.THW051.geometry_measure_of_valid g hg).1
  exact (hC (by norm_num) g hg r i univ τ isOpen_univ hfinite
    (stateValid_region_mono (subset_univ O) hτ) hk 1 zero_lt_one).1

/-- Reconstruct both form marginals while preserving their scalar kernels exactly. -/
theorem ColorMarginalDomainsStatement_of_ensembles
    (hi : InsideEnsembleStatement) (ho : OutsideEnsembleStatement) :
    SFLean.Full.Contrib.DEDUP.ColorMarginalDomainsStatement := by
  intro hke p hg J O m σ l hO hm hσ hk hl hw hsum hspectral
  have hin (j : Fin (J+1)) :
      ∃ ρ : State p.geometry j.val,
        stateKernel ρ = stateKernel (l.inside j) ∧
        (0 < l.weight j → stateValid (radius p) O ρ ∧
          finiteKinetic ρ ∧ finiteEntropy ρ) := by
    by_cases hj : 0 < l.weight j
    · obtain ⟨v, hv, hform, he⟩ :=
        hi p hg J O m σ l hO hm hσ hk hl j hj (hspectral j hj).1
      have hvalid := reconstructedState_valid hv hform (hspectral j hj).1 he
      have hkin := reconstructedState_finiteKinetic hv (hspectral j hj).1 he
      exact ⟨reconstructedState _ v (l.inside j), reconstructedState_kernel _ _ _,
        fun _ => ⟨hvalid, hkin, finiteEntropy_of_kineticEntropy hke hg hvalid hkin⟩⟩
    · exact ⟨l.inside j, rfl, fun h => (hj h).elim⟩
  have hout (j : Fin (J+1)) :
      ∃ ρ : State p.geometry (J-j.val),
        stateKernel ρ = stateKernel (l.outside j) ∧
        (0 < l.weight j → stateValid (radius p) univ ρ ∧
          finiteKinetic ρ ∧ finiteEntropy ρ) := by
    by_cases hj : 0 < l.weight j
    · obtain ⟨v, hv, hform, he⟩ :=
        ho p hg J O m σ l hO hm hσ hk hl j hj (hspectral j hj).2
      have hvalid := reconstructedState_valid hv hform (hspectral j hj).2 he
      have hkin := reconstructedState_finiteKinetic hv (hspectral j hj).2 he
      exact ⟨reconstructedState _ v (l.outside j), reconstructedState_kernel _ _ _,
        fun _ => ⟨hvalid, hkin, finiteEntropy_of_kineticEntropy hke hg hvalid hkin⟩⟩
    · exact ⟨l.outside j, rfl, fun h => (hj h).elim⟩
  choose ins hins hvalidin using hin
  choose outs houts hvalidout using hout
  let l' : LocalizationData p.geometry J := ⟨l.weight, ins, outs⟩
  refine ⟨l', ?_, hw, hsum, ?_⟩
  · simpa only [localizationRelation, l', hins, houts] using hl
  · intro j hj
    exact ⟨(hvalidin j hj).1, (hvalidin j hj).2.1, (hvalidin j hj).2.2,
      (hvalidout j hj).1, (hvalidout j hj).2.1, (hvalidout j hj).2.2⟩

end SFLean.Full.W.DEDUP16
