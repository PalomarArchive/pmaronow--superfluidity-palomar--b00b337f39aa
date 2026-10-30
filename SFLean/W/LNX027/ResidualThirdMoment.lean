module

public import SFLean.Full.NCRI.InsertionRefinements
public import SFLean.Full.Defs.Paths.OAIBridge
public import OAI.Analysis.HardSphere.Bridges.BridgeNoise

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LNX027
open SFLean.Full.NCRI

def scalarBridges (ω : SFLean.Full.Defs.Paths.Direction 1 → SFLean.Full.Defs.Paths.Noise) :
    OAI.HardSphere.Bridge.Noise :=
  fun c => SFLean.Full.Defs.Paths.bridge (ω (0,c))

theorem scalarBridges_preserving :
    MeasurePreserving scalarBridges (SFLean.Full.Defs.Paths.independentNoise 1)
      OAI.HardSphere.Bridge.law := by
  let : IsProbabilityMeasure SFLean.Full.Defs.Paths.noiseLaw := by
    unfold SFLean.Full.Defs.Paths.noiseLaw
    infer_instance
  let hr := measurePreserving_piCongrLeft
    (fun _ : Fin 3 => SFLean.Full.Defs.Paths.noiseLaw)
    (Equiv.uniqueProd (Fin 3) (Fin 1))
  have hb : MeasurePreserving SFLean.Full.Defs.Paths.bridge
      SFLean.Full.Defs.Paths.noiseLaw OAI.HardSphere.Wiener.bridgeLaw :=
    ⟨SFLean.Full.Defs.Paths.measurable_bridge,
      SFLean.Full.Defs.Paths.OAIBridge.bridge_correspondence.2⟩
  exact (measurePreserving_pi _ _ (fun _ : Fin 3 => hb)).comp hr

def centeredPath (β : Duration) (b : OAI.HardSphere.Bridge.Noise) : Path :=
  ⟨fun s => WithLp.toLp 2 (fun c => Real.sqrt (2*β.val)*b c s), by fun_prop⟩

theorem centeredPath_continuous (β : Duration) : Continuous (centeredPath β) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : OAI.HardSphere.Bridge.Noise × Time =>
    WithLp.toLp 2 (fun c => Real.sqrt (2*β.val)*p.1 c p.2))
  fun_prop

theorem centeredPath_law (β : Duration) :
    bridgeLaw β 0 0 = OAI.HardSphere.Bridge.law.map (centeredPath β) := by
  have hm : Continuous (fun z : SFLean.Full.Defs.Paths.ContainerPath 1 =>
      SFLean.Full.Defs.Paths.containerParticlePath 1 z 0) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : SFLean.Full.Defs.Paths.ContainerPath 1 × Time => p.1 p.2 0)
    fun_prop
  rw [bridgeLaw, SFLean.Full.Defs.Paths.singleBridge,
    SFLean.Full.Defs.Paths.normalizedEuclideanBridge,
    Measure.map_map hm.measurable (SFLean.Full.Defs.Paths.measurable_euclideanPaths _ _ _ _),
    ← scalarBridges_preserving.map_eq,
    Measure.map_map (centeredPath_continuous β).measurable scalarBridges_preserving.measurable]
  congr 1
  funext ω
  ext s c
  simp [SFLean.Full.Defs.Paths.containerParticlePath, SFLean.Full.Defs.Paths.euclideanPaths,
    centeredPath, scalarBridges]

theorem euclidean_norm_le_sum (x : R3) : ‖x‖ ≤ ∑ c : Fin 3, ‖x c‖ := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  constructor
  · positivity
  · simp only [Fin.sum_univ_three]
    nlinarith [norm_nonneg (x 0), norm_nonneg (x 1), norm_nonneg (x 2),
      mul_nonneg (norm_nonneg (x 0)) (norm_nonneg (x 1)),
      mul_nonneg (norm_nonneg (x 0)) (norm_nonneg (x 2)),
      mul_nonneg (norm_nonneg (x 1)) (norm_nonneg (x 2))]

theorem prefixSize_nonneg (β : Duration) (τ : ℝ) (hτ : 0 ≤ τ) (w : Path) :
    0 ≤ Local.prefixSize β τ w := by
  have hmem : ‖w 0‖ ∈ {x | ∃ s : Time, s.val ≤ τ/β.val ∧ x = ‖w s‖} :=
    ⟨0, div_nonneg hτ β.property.le, rfl⟩
  have hb : BddAbove {x | ∃ s : Time, s.val ≤ τ/β.val ∧ x = ‖w s‖} := by
    refine ⟨‖w‖, ?_⟩
    rintro x ⟨s, hs, rfl⟩
    exact ContinuousMap.norm_coe_le_norm w s
  exact (norm_nonneg (w 0)).trans (le_csSup hb hmem)

theorem prefixSize_le (β : Duration) (τ : ℝ) (hτ : 0 ≤ τ)
    (u : Time) (hu : u.val = τ/β.val) (b : OAI.HardSphere.Bridge.Noise) :
    Local.prefixSize β τ (centeredPath β b) ≤
      Real.sqrt (2*β.val)*OAI.HardSphere.Bridge.prefixSize u b := by
  apply csSup_le
  · exact ⟨‖centeredPath β b 0‖, 0, div_nonneg hτ β.property.le, rfl⟩
  · rintro x ⟨s, hs, rfl⟩
    calc
      _ ≤ ∑ c : Fin 3, ‖centeredPath β b s c‖ := euclidean_norm_le_sum _
      _ = Real.sqrt (2*β.val)*(∑ c : Fin 3, ‖b c s‖) := by
        simp [centeredPath, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        exact Finset.sum_le_sum fun c _ =>
          OAI.HardSphere.Bridge.prefix_norm_eval u s (hu ▸ hs) (b c)

theorem physical_scale (β : Duration) (τ : ℝ) (hτ : 0 ≤ τ)
    (u : Time) (hu : u.val = τ/β.val) :
    (Real.sqrt (2*β.val))^3 * (Real.sqrt u.val)^3 =
      (Real.sqrt 2)^3 * τ ^ (3/2 : ℝ) := by
  have hβ := β.property
  rw [hu, ← mul_pow, ← Real.sqrt_mul (by positivity)]
  have he : 2*β.val*(τ/β.val) = 2*τ := by
    field_simp
  rw [he, Real.sqrt_mul (by norm_num), mul_pow]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hτ]
  norm_num

theorem ResidualThirdMomentStatement_holds :
    SFLean.Full.NCRI.Local.ResidualThirdMomentStatement := by
  refine ⟨3072*(OAI.HardSphere.Wiener.normCubeMean+1), ?_, ?_⟩
  · have hm := OAI.HardSphere.Wiener.normCubeMean_nonneg
    positivity
  intro β τ hτ hτβ
  let u : Time := ⟨τ/β.val, (div_pos hτ β.property).le,
    (div_le_one β.property).mpr hτβ⟩
  have hint : Integrable (fun b : OAI.HardSphere.Bridge.Noise =>
      (Real.sqrt (2*β.val)*OAI.HardSphere.Bridge.prefixSize u b)^3)
      OAI.HardSphere.Bridge.law := by
    simpa only [mul_pow] using
      (OAI.HardSphere.Bridge.prefixSize_cube_integrable u).const_mul
        ((Real.sqrt (2*β.val))^3)
  have hmean : (∫ b : OAI.HardSphere.Bridge.Noise,
      (Real.sqrt (2*β.val)*OAI.HardSphere.Bridge.prefixSize u b)^3
      ∂OAI.HardSphere.Bridge.law) ≤
      3072*(OAI.HardSphere.Wiener.normCubeMean+1)*τ ^ (3/2 : ℝ) := by
    simp only [mul_pow, integral_const_mul]
    calc
      _ ≤ (Real.sqrt (2*β.val))^3 *
          (384*(Real.sqrt u.val)^3*OAI.HardSphere.Wiener.normCubeMean) :=
        mul_le_mul_of_nonneg_left (OAI.HardSphere.Bridge.prefixSize_cube_mean u)
          (by positivity)
      _ = 384*((Real.sqrt (2*β.val))^3*(Real.sqrt u.val)^3)*
          OAI.HardSphere.Wiener.normCubeMean := by ring
      _ = (384*(Real.sqrt 2)^3*OAI.HardSphere.Wiener.normCubeMean)*τ ^ (3/2 : ℝ) := by
        rw [physical_scale β τ hτ.le u rfl]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hτ.le _)
        have hsqrt : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_iff]
          norm_num
        have hc := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hsqrt 3
        have hm := OAI.HardSphere.Wiener.normCubeMean_nonneg
        nlinarith
  rw [centeredPath_law]
  calc
    _ ≤ ∫⁻ b, ENNReal.ofReal (Local.prefixSize β τ (centeredPath β b)^3)
        ∂OAI.HardSphere.Bridge.law :=
      lintegral_map_le (fun w : Path => ENNReal.ofReal (Local.prefixSize β τ w^3))
        (centeredPath_continuous β).measurable.aemeasurable
    _ ≤ ∫⁻ b, ENNReal.ofReal
        ((Real.sqrt (2*β.val)*OAI.HardSphere.Bridge.prefixSize u b)^3)
        ∂OAI.HardSphere.Bridge.law := by
      apply lintegral_mono
      intro b
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (prefixSize_nonneg β τ hτ.le _)
          (prefixSize_le β τ hτ.le u rfl b) 3)
    _ = ENNReal.ofReal (∫ b : OAI.HardSphere.Bridge.Noise,
        (Real.sqrt (2*β.val)*OAI.HardSphere.Bridge.prefixSize u b)^3
        ∂OAI.HardSphere.Bridge.law) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal hint
      exact ae_of_all _ fun b => pow_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (OAI.HardSphere.Bridge.prefixSize_nonneg u b)) 3
    _ ≤ _ := ENNReal.ofReal_le_ofReal hmean

end SFLean.Full.W.LNX027
