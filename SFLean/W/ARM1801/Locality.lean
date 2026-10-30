module

public import SFLean.W.THW021.ScalarInjectivity
public import SFLean.W.THW036.Fiber

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM1801

open SFLean.Full.Thermal.Energy

theorem form_gradient_zero_on_open {g : Geometry} {r : ℝ} {j : ℕ}
    {O : Set Point} {b : Bool} {u : Jet g j}
    (hu : u ∈ formDomain g r j O b) {U : Set (Config j)} (hU : IsOpen U)
    (hz : ∀ᵐ X ∂configLaw g j, X ∈ U → u.1 X = 0) :
    ∀ᵐ X ∂configLaw g j, X ∈ U → ∀ p : Direction j, u.2 p X = 0 := by
  let ν := Measure.pi (fun _ : Fin j => euclideanLaw)
  have hν : ν.IsAddHaarMeasure := by
    dsimp [ν, euclideanLaw, realLaw]
    infer_instance
  letI := hν
  obtain ⟨S, hS, hμ⟩ := SFLean.Full.W.THW021.configLaw_eq_restrict_open g j
  have hfinite : IsFiniteMeasureOnCompacts (configLaw g j) := by
    rw [hμ]
    infer_instance
  letI := hfinite
  have hp (p : Direction j) :
      ∀ᵐ X ∂configLaw g j, X ∈ U ∩ S → u.2 p X = 0 := by
    apply (hU.inter hS).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp (u.2 p)).locallyIntegrable (by norm_num)).locallyIntegrableOn (U ∩ S))
    intro φ hφ hc hs
    rw [SFLean.Full.W.THW021.form_ibp g j ν S hμ r O b u hu p φ hφ hc
      (hs.trans inter_subset_right)]
    apply neg_eq_zero.mpr
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with X hX
    change _ = (0 : ℂ)
    by_cases hm : X ∈ U
    · rw [hX hm, smul_zero]
    · have hn : X ∉ tsupport (fun X =>
          fderiv ℝ φ X (Pi.single p.1 (Pi.single p.2 1))) := by
        intro ht
        exact hm (hs (tsupport_fderiv_apply_subset ℝ _ ht)).1
      rw [image_eq_zero_of_notMem_tsupport hn, zero_smul]
  have hmem : ∀ᵐ X ∂configLaw g j, X ∈ S := by
    rw [hμ]
    exact ae_restrict_mem hS.measurableSet
  filter_upwards [ae_all_iff.mpr hp, hmem] with X hX hXS hXU p
  exact hX p ⟨hXU, hXS⟩

theorem old_gradient_zero_below_mass {L : OAI.HardSphere.Length} {r : ℝ}
    {w : Orbital} {j : ℕ} {u : Jet (.torus L) j}
    (hw : orbitalValid (.torus L) w)
    (hu : u ∈ formDomain (.torus L) r j univ false)
    (hm : ∀ᵐ X ∂configLaw (.torus L) j,
      u.1 X ≠ 0 → 3/4 ≤ fiberMass (.torus L) r w X) :
    ∀ᵐ X ∂configLaw (.torus L) j,
      fiberMass (.torus L) r w X < 3/4 → ∀ p : Direction j, u.2 p X = 0 := by
  apply form_gradient_zero_on_open hu
    (isOpen_lt (SFLean.Full.W.THW036.continuous_fiberMass (.torus L) r w hw)
      continuous_const)
  filter_upwards [hm] with X hX hlow
  by_contra hnonzero
  exact (not_lt_of_ge (hX hnonzero)) hlow

end SFLean.Full.W.ARM1801
