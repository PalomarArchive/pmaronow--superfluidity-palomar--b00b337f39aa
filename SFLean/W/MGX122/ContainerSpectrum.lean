module

public import SFLean.W.MGX122.Spectrum
public import SFLean.W.MGX122.FormBounds
public import SFLean.W.MGX122.HeatSums
public import SFLean.W.OPW031.WeightedHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Function Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX122

open SFLean.Full.Magnetic SFLean.Full.Operators SFLean.Full.W.OPW020

theorem minmax_domain_mono {N : ℕ} (D E : Set (ContainerJet N)) (hDE : D ⊆ E)
    (k : ℕ) : minmax scalar E kinetic k ≤ minmax scalar D kinetic k := by
  apply le_sInf
  rintro r ⟨F, hF, hdim, hFD, rfl⟩
  exact sInf_le ⟨F, hF, hdim, hFD.trans hDE, rfl⟩

theorem kinetic_heat_finite (g : Gas) (hg : ValidGas g) (t : ℝ) (ht : 0 < t) :
    heatSum scalar (gasDomain g) kinetic t ≠ ⊤ := by
  have hs := kinetic_eigenfamily g hg
  have hN : 0 < g.N := lt_of_lt_of_le Nat.zero_lt_one hg.1
  obtain ⟨R, hR, hU⟩ := containingCube (container g) (container_bounded g hg)
  have hDE : gasDomain g ⊆ containerFormDomain g.N (cube R) g.exclusion :=
    containerDomainMonotonicity g.N (container g) (cube R) g.exclusion hU
  have hpower (n : ℕ) (hn : 0 < n) : (n : ℝ) ^ 2 / (4 * R ^ 2) ≤
      (minmax scalar (gasDomain g) kinetic (n ^ coordinateCount g.N)).toReal := by
    have hh := (minmax_cube_power_bound hN hR g.exclusion hn).trans
      (minmax_domain_mono _ _ hDE _)
    simpa only [EReal.toReal_coe] using
      EReal.toReal_le_toReal hh (EReal.coe_ne_bot _) (hs.1 _).2
  have hd : 0 < coordinateCount g.N := by
    simp [coordinateCount, Direction]
    omega
  have hf := heat_finite_of_power_bound
    (fun k => (minmax scalar (gasDomain g) kinetic k).toReal)
    hs.2.2.2.2.1 hd (show 0 < 4 * R ^ 2 by positivity) hpower ht
  have hw (k : ℕ) : heatWeight t (minmax scalar (gasDomain g) kinetic k) =
      ENNReal.ofReal (Real.exp (-t * (minmax scalar (gasDomain g) kinetic k).toReal)) := by
    simp only [heatWeight, ite_eq_right (hs.1 k).2, ite_eq_right (hs.1 k).1]
  simpa only [heatSum, hw] using hf

theorem kinetic_weighted_heat_finite (g : Gas) (hg : ValidGas g) :
    ∀ (m : ℕ) (t : ℝ), 0 < t → weightedHeatSum scalar (gasDomain g) kinetic m t ≠ ⊤ := by
  have hs := kinetic_eigenfamily g hg
  apply SFLean.Full.W.OPW031.WeightedHeatFinitenessStatement_holds
    scalar (gasDomain g) kinetic hs.1
  · refine ⟨0, ?_⟩
    exact eigenfamily_lowerBound _ _ _ _ _ 0 (kineticPairLaws _) hs.2
      (fun u _ => by simpa using kinetic_nonnegative u)
  · exact kinetic_heat_finite g hg

theorem kinetic_partition_positive (g : Gas) (hg : ValidGas g) :
    PositivePartition (kineticPartition g) := by
  refine ⟨ne_of_gt (positiveHeat scalar (gasDomain g) kinetic
    (kinetic_eigenfamily g hg).1 g.temperature.val⁻¹), ?_⟩
  exact kinetic_heat_finite g hg _ (inv_pos.mpr g.temperature.property)

theorem angularPair_zero_field {N : ℕ} (center : SFLean.Full.Operators.R3)
    (v u : ContainerJet N) : angularPair 0 center v u = 0 := by
  simp [angularPair, angularIntegrand, SFLean.Full.Operators.cross3, crossProduct]

theorem rotating_partition_zero (g : Gas) :
    rotatingPartition g 0 0 = kineticPartition g := by
  have he : (rotatingVectorEnergy 0 0 : ContainerJet g.N → ℝ) = kinetic := by
    funext u
    simp [rotatingVectorEnergy, angularPair_zero_field]
  unfold rotatingPartition kineticPartition
  rw [he]

theorem N19ContainerSpectrumStatement_holds :
    SFLean.Full.Magnetic.N19ContainerSpectrumStatement := by
  intro g hg
  exact ⟨kinetic_eigenfamily g hg, kinetic_partition_positive g hg,
    rotating_partition_zero g, kinetic_weighted_heat_finite g hg⟩

end SFLean.Full.W.MGX122
