module

public import SFLean.W.CMM24.Bounds

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM24

open SFLean.Full.Contrib.CMM SFLean.Full.Contrib.CMM24
open SFLean.Full.Thermal.Sandwich SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (R3 Start Time)

theorem mixedFieldKernel_zero_of_outside_container (a : Application)
    (U : Set R3) (hg : a.q.geometry = .container U) (W : R3 → ℝ) (u : ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N)
    (hX : X ∉ colorAllowed a.geometry σ) : mixedFieldKernel a W u σ X Y = 0 := by
  let μ (i : Fin a.q.N) := freeBridge a.q.geometry 1
    (kineticCoefficient 3 σ i * u) (fun _ => X i) (fun _ => Y i)
  let (i : Fin a.q.N) : IsFiniteMeasure (μ i) :=
    ⟨lt_top_iff_ne_top.mpr (SFLean.Full.W.F2SAN009.freeBridge_mass_ne_top _ _ _ _ _)⟩
  have hstart (i : Fin a.q.N) : ∀ᵐ w ∂μ i, w SFLean.Full.Defs.Paths.zeroTime 0 = X i := by
    have h := Measure.ae_smul_measure
      (SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint 1
        (duration (kineticCoefficient 3 σ i * u)) (fun _ => X i) (fun _ => Y i)).2
      (SFLean.Full.Defs.Paths.endpointWeight 1
        (duration (kineticCoefficient 3 σ i * u)) (fun _ => X i) (fun _ => Y i))
    have he : μ i = SFLean.Full.Defs.Paths.euclideanBridge 1
        (duration (kineticCoefficient 3 σ i * u)) (fun _ => X i) (fun _ => Y i) := by
      simp only [μ, hg, freeBridge]
    rw [he]
    exact h.mono fun w hw => congrFun hw.1 0
  have hp : (fun w i => w i SFLean.Full.Defs.Paths.zeroTime 0) =ᵐ[Measure.pi μ]
      (fun _ => X) := Measure.ae_eq_pi hstart
  let S : Set (Fin a.q.N → Path 1) := {w | ∀ v : Time,
    (fun i => canonical a.q.geometry (w i v 0)) ∈ colorAllowed a.geometry σ}
  have hnot : ∀ᵐ w ∂Measure.pi μ, w ∉ S := by
    filter_upwards [hp] with w hw hS
    apply hX
    have hz := hS SFLean.Full.Defs.Paths.zeroTime
    simpa only [hg, canonical, hw] using hz
  have hzero : (Measure.pi μ).restrict S = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [Measure.restrict_apply_univ]
    simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hnot
  change ENNReal.ofReal (Real.exp (-u * sectorGap a.geometry σ)) *
    (∫⁻ w, ENNReal.ofReal (Real.exp
      (u * timePotential W (SFLean.Full.W.F2SAN005.assemblePaths a.q.N w)))
      ∂(Measure.pi μ).restrict S) = 0
  rw [hzero, lintegral_zero_measure, mul_zero]

theorem mixedLoopIntegral_ne_top (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField a.q.geometry W) (u : ℝ) (hu : 0 ≤ u)
    (σ : Assignment a.q.N (a.nstar + 1)) (π : Equiv.Perm (Fin a.q.N)) :
    (∫⁻ X, mixedFieldKernel a W u σ X (fun i => X (π i))
      ∂positionLaw a.q.geometry a.q.N) ≠ ⊤ := by
  cases hg : a.q.geometry with
  | torus L =>
    rw [← hg]
    have hfinite : positionLaw a.q.geometry a.q.N univ ≠ ⊤ := by
      simpa only [hg, positionLaw] using
        (SFLean.Full.W.PATH024.startLaw_finite a.q.N L).ne
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (mixedBound_ne_top a u σ) hfinite)
    calc
      _ ≤ ∫⁻ _X, mixedBound a u σ ∂positionLaw a.q.geometry a.q.N :=
        lintegral_mono fun X =>
          mixedFieldKernel_uniform_bound a W hW u hu σ X (fun i => X (π i))
      _ = _ := lintegral_const _
  | container U =>
    rw [← hg]
    have hs : Function.support (fun X => mixedFieldKernel a W u σ X (fun i => X (π i))) ⊆
        colorAllowed a.geometry σ := by
      intro X hX
      by_contra h
      exact hX (mixedFieldKernel_zero_of_outside_container a U hg W u σ X _ h)
    rw [← setLIntegral_eq_of_support_subset hs]
    change (∫⁻ X, mixedFieldKernel a W u σ X (fun i => X (π i)) ∂sectorLaw a σ) ≠ ⊤
    let := sectorLaw_finite a ha σ
    apply ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (mixedBound_ne_top a u σ)
        (measure_ne_top (sectorLaw a σ) univ))
    calc
      _ ≤ ∫⁻ _X, mixedBound a u σ ∂sectorLaw a σ :=
        lintegral_mono fun X =>
          mixedFieldKernel_uniform_bound a W hW u hu σ X (fun i => X (π i))
      _ = _ := lintegral_const _

attribute [local irreducible] mixedFieldKernel

theorem coloredLoop_ne_top (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField a.q.geometry W) : coloredLoop a W ≠ ⊤ := by
  have ht : 0 ≤ beta a.q := (inv_pos.mpr ha.2.1.2.2.2.2.2.1).le
  have hm (π : Equiv.Perm (Fin a.q.N)) (σ : Assignment a.q.N (a.nstar + 1)) :
      Measurable (fun X : Start a.q.N => if (∀ i, σ (π i) = σ i) then
        mixedFieldKernel a W (beta a.q) σ X (fun i => X (π i)) else 0) := by
    by_cases h : ∀ i, σ (π i) = σ i
    · simp only [ite_eq_left h]
      have hmap : Measurable (fun X : Start a.q.N => (X, fun i => X (π i))) :=
        measurable_id.prodMk (measurable_pi_iff.mpr fun i => measurable_pi_apply (π i))
      simpa only [Function.comp_def] using
        (measurable_mixedFieldKernel a ha W hW (beta a.q) σ).comp hmap
    · simp only [ite_eq_right h]
      exact measurable_const
  unfold coloredLoop
  apply ENNReal.mul_ne_top
  · apply ENNReal.inv_ne_top.mpr
    exact_mod_cast Nat.factorial_ne_zero a.q.N
  · rw [lintegral_finsetSum _ (fun π _ => Finset.measurable_sum _ (fun σ _ => hm π σ))]
    apply ENNReal.sum_ne_top.mpr
    intro π _
    rw [lintegral_finsetSum _ (fun σ _ => hm π σ)]
    apply ENNReal.sum_ne_top.mpr
    intro σ _
    by_cases h : ∀ i, σ (π i) = σ i
    · simp only [ite_eq_left h]
      exact mixedLoopIntegral_ne_top a ha W hW _ ht σ π
    · simp only [ite_eq_right h, lintegral_zero, ne_eq, ENNReal.zero_ne_top, not_false_eq_true]

end SFLean.Full.W.CMM24
