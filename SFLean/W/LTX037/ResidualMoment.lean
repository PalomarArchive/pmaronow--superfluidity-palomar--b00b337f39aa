module

public import SFLean.W.LTX037.NearbyRows
public import SFLean.W.PATH001.Physical
public import OAI.Analysis.HardSphere.Bridges.BridgeMoment

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators
open SFLean.Full.Defs.Paths SFLean.Full.Torus

namespace SFLean.Full.W.LTX037

def prefixPath (u : Time) (b : ContainerPath 1) : C(Time, R3) :=
  ⟨fun s => b (OAI.HardSphere.Wiener.prefixTime u s) 0, by
    unfold OAI.HardSphere.Wiener.prefixTime
    fun_prop⟩

theorem prefixPath_continuous (u : Time) : Continuous (prefixPath u) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath 1 × Time =>
    p.1 (OAI.HardSphere.Wiener.prefixTime u p.2) 0)
  unfold OAI.HardSphere.Wiener.prefixTime
  fun_prop

theorem prefixSize_eq_norm (β : Duration) (τ : ℝ) (hτ : 0 < τ) (hτβ : τ ≤ β.val)
    (b : ContainerPath 1) :
    prefixSize β τ b = ‖prefixPath ⟨τ/β.val,
      div_nonneg hτ.le β.property.le, (div_le_one β.property).mpr hτβ⟩ b‖ := by
  let u : Time := ⟨τ/β.val, div_nonneg hτ.le β.property.le,
    (div_le_one β.property).mpr hτβ⟩
  have hu : 0 < u.val := div_pos hτ β.property
  have hne : {x | ∃ s : Time, s.val ≤ τ/β.val ∧ x = ‖b s 0‖}.Nonempty :=
    ⟨‖b zeroTime 0‖, zeroTime, hu.le, rfl⟩
  have hbdd : BddAbove {x | ∃ s : Time, s.val ≤ τ/β.val ∧ x = ‖b s 0‖} := by
    refine ⟨‖b‖, ?_⟩
    rintro x ⟨s, _, rfl⟩
    exact (norm_le_pi_norm (b s) 0).trans (ContinuousMap.norm_coe_le_norm b s)
  have hnonneg : 0 ≤ prefixSize β τ b :=
    (norm_nonneg _).trans (le_csSup hbdd ⟨zeroTime, hu.le, rfl⟩)
  apply le_antisymm
  · apply csSup_le hne
    rintro x ⟨s, hs, rfl⟩
    let q : Time := ⟨s.val/u.val, div_nonneg s.property.1 hu.le,
      (div_le_one hu).mpr hs⟩
    have hq : OAI.HardSphere.Wiener.prefixTime u q = s := by
      apply Subtype.ext
      change u.val*(s.val/u.val) = s.val
      exact mul_div_cancel₀ _ hu.ne'
    simpa only [prefixPath, ContinuousMap.coe_mk, hq] using
      ContinuousMap.norm_coe_le_norm (prefixPath u b) q
  · apply (ContinuousMap.norm_le _ hnonneg).mpr
    intro q
    exact le_csSup hbdd ⟨OAI.HardSphere.Wiener.prefixTime u q,
      OAI.HardSphere.Wiener.prefixTime_le u q, rfl⟩

theorem prefixSize_continuous (β : Duration) (τ : ℝ) (hτ : 0 < τ) (hτβ : τ ≤ β.val) :
    Continuous (prefixSize β τ) := by
  simp_rw [funext (prefixSize_eq_norm β τ hτ hτβ)]
  exact (prefixPath_continuous _).norm

def centeredPhysical (β : Duration) (b : OAI.HardSphere.Bridge.Noise) : ContainerPath 1 :=
  ⟨fun s _ => WithLp.toLp 2 (fun c => Real.sqrt (2*β.val)*b c s), by fun_prop⟩

theorem centeredPhysical_continuous (β : Duration) : Continuous (centeredPhysical β) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : OAI.HardSphere.Bridge.Noise × Time =>
    fun _ : Fin 1 => WithLp.toLp 2 (fun c => Real.sqrt (2*β.val)*p.1 c p.2))
  fun_prop

theorem centeredPhysical_law (β : Duration) :
    normalizedEuclideanBridge 1 β 0 0 =
      OAI.HardSphere.Bridge.law.map (centeredPhysical β) := by
  let f (ω : Direction 1 → Noise) : OAI.HardSphere.Bridge.Noise :=
    fun c => OAI.HardSphere.Wiener.bridge (ω (0,c))
  have hf : Measurable f := Measurable.of_eval fun c =>
    OAI.HardSphere.Wiener.measurable_bridge.comp (measurable_pi_apply (0,c))
  have hLaw : (independentNoise 1).map f = OAI.HardSphere.Bridge.law := by
    let g : (Fin 3 → Noise) → OAI.HardSphere.Bridge.Noise :=
      fun ω c => OAI.HardSphere.Wiener.bridge (ω c)
    have hg : Measurable g := Measurable.of_eval fun c =>
      OAI.HardSphere.Wiener.measurable_bridge.comp (measurable_pi_apply c)
    have he : (independentNoise 1).map f =
        SFLean.Full.W.PATH001.spatialNoiseLaw.map g := by
      rw [← SFLean.Full.W.PATH001.spatialNoise_preserving.map_eq,
        Measure.map_map hg SFLean.Full.W.PATH001.spatialNoise_preserving.measurable]
      rfl
    rw [he]
    change (Measure.pi (fun _ : Fin 3 => OAI.HardSphere.Wiener.law)).map
      (fun ω c => OAI.HardSphere.Wiener.bridge (ω c)) = _
    rw [Measure.pi_map_pi (fun _ => OAI.HardSphere.Wiener.measurable_bridge.aemeasurable)]
    rfl
  rw [← hLaw, Measure.map_map (centeredPhysical_continuous β).measurable hf]
  unfold normalizedEuclideanBridge
  congr 1
  funext ω
  ext s i c
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [euclideanPaths, centeredPhysical, f, OAIBridge.bridge_correspondence.1]

theorem centered_prefix_bound (β : Duration) (τ : ℝ) (hτ : 0 < τ) (hτβ : τ ≤ β.val)
    (b : OAI.HardSphere.Bridge.Noise) :
    prefixSize β τ (centeredPhysical β b) ≤ Real.sqrt (2*β.val)*
      OAI.HardSphere.Bridge.prefixSize ⟨τ/β.val, div_nonneg hτ.le β.property.le,
        (div_le_one β.property).mpr hτβ⟩ b := by
  rw [prefixSize_eq_norm β τ hτ hτβ]
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _)
    (OAI.HardSphere.Bridge.prefixSize_nonneg _ _))).mpr
  intro q
  let u : Time := ⟨τ/β.val, div_nonneg hτ.le β.property.le,
    (div_le_one β.property).mpr hτβ⟩
  change ‖Real.sqrt (2*β.val) •
    WithLp.toLp 2 (fun c => b c (OAI.HardSphere.Wiener.prefixTime u q))‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ c, ‖b c (OAI.HardSphere.Wiener.prefixTime u q)‖ := by
      rw [EuclideanSpace.norm_eq]
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · simp only [Fin.sum_univ_three]
        have h0 := norm_nonneg (b 0 (OAI.HardSphere.Wiener.prefixTime u q))
        have h1 := norm_nonneg (b 1 (OAI.HardSphere.Wiener.prefixTime u q))
        have h2 := norm_nonneg (b 2 (OAI.HardSphere.Wiener.prefixTime u q))
        change _ ≤ _
        nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h0 h2]
    _ ≤ ∑ c, ‖OAI.HardSphere.Wiener.prefixMap u (b c)‖ :=
      Finset.sum_le_sum (fun c _ => ContinuousMap.norm_coe_le_norm
        (OAI.HardSphere.Wiener.prefixMap u (b c)) q)

theorem ResidualThirdMomentStatement_holds : ResidualThirdMomentStatement := by
  let C := 384*(Real.sqrt 2)^3*OAI.HardSphere.Wiener.normCubeMean + 1
  have hmean := OAI.HardSphere.Wiener.normCubeMean_nonneg
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro β τ hτ hτβ
  let u : Time := ⟨τ/β.val, div_nonneg hτ.le β.property.le,
    (div_le_one β.property).mpr hτβ⟩
  have hscale : (Real.sqrt (2*β.val))^3*(Real.sqrt u.val)^3 =
      (Real.sqrt 2)^3*τ^(3/2 : ℝ) := by
    rw [← mul_pow, ← Real.sqrt_mul (mul_nonneg (by norm_num) β.property.le)]
    have he : (2*β.val)*u.val = 2*τ := by
      dsimp [u]
      field_simp [β.property.ne']
    rw [he, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    congr 1
    norm_num
  have hdom : Integrable (fun b : OAI.HardSphere.Bridge.Noise =>
      (Real.sqrt (2*β.val)*OAI.HardSphere.Bridge.prefixSize u b)^3)
        OAI.HardSphere.Bridge.law := by
    simpa only [mul_pow] using
      (OAI.HardSphere.Bridge.prefixSize_cube_integrable u).const_mul
        ((Real.sqrt (2*β.val))^3)
  have hdom0 : ∀ b : OAI.HardSphere.Bridge.Noise,
      0 ≤ (Real.sqrt (2*β.val)*OAI.HardSphere.Bridge.prefixSize u b)^3 := by
    intro b
    exact pow_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (OAI.HardSphere.Bridge.prefixSize_nonneg _ _)) _
  rw [centeredPhysical_law β, lintegral_map
    (f := fun b : ContainerPath 1 => ENNReal.ofReal (prefixSize β τ b^3))
    (((prefixSize_continuous β τ hτ hτβ).pow 3).measurable.ennreal_ofReal)
    (centeredPhysical_continuous β).measurable]
  calc
    (∫⁻ b, ENNReal.ofReal (prefixSize β τ (centeredPhysical β b)^3)
        ∂OAI.HardSphere.Bridge.law) ≤
        ∫⁻ b, ENNReal.ofReal
          ((Real.sqrt (2*β.val)*OAI.HardSphere.Bridge.prefixSize u b)^3)
            ∂OAI.HardSphere.Bridge.law := by
      apply lintegral_mono
      intro b
      apply ENNReal.ofReal_le_ofReal
      have hnonneg : 0 ≤ prefixSize β τ (centeredPhysical β b) := by
        rw [prefixSize_eq_norm β τ hτ hτβ]
        exact norm_nonneg _
      exact pow_le_pow_left₀ hnonneg (centered_prefix_bound β τ hτ hτβ b) 3
    _ = ENNReal.ofReal ((Real.sqrt (2*β.val))^3*
        ∫ b, (OAI.HardSphere.Bridge.prefixSize u b)^3
          ∂OAI.HardSphere.Bridge.law) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hdom (ae_of_all _ hdom0)]
      simp_rw [mul_pow, integral_const_mul]
    _ ≤ ENNReal.ofReal ((Real.sqrt (2*β.val))^3*
        (384*(Real.sqrt u.val)^3*OAI.HardSphere.Wiener.normCubeMean)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (OAI.HardSphere.Bridge.prefixSize_cube_mean u) (by positivity))
    _ = ENNReal.ofReal ((384*(Real.sqrt 2)^3*OAI.HardSphere.Wiener.normCubeMean)*
        τ^(3/2 : ℝ)) := by
      congr 1
      calc
        _ = 384*OAI.HardSphere.Wiener.normCubeMean*
            ((Real.sqrt (2*β.val))^3*(Real.sqrt u.val)^3) := by ring
        _ = _ := by rw [hscale]; ring
    _ ≤ ENNReal.ofReal (C*τ^(3/2 : ℝ)) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
        (Real.rpow_nonneg hτ.le _)

end SFLean.Full.W.LTX037
