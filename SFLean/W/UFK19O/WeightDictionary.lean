module

public import SFLean.W.UFK19O.LatticeSplit
public import SFLean.W.UFK07S.Dictionary
public import SFLean.W.UFK18S.KernelFacts

@[expose] public section

/-! The literal weighted periodic mass is the lattice sum of the projected path weight, and
the convolution of two weighted periodic masses is the lattice sum of the split weight. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK19O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths SFLean.Full.W.UFK07S

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

/-- Projection of a cover path to the periodic quotient. -/
def projPath (L : Operators.Length) (p : C(Time, ι → ℝ)) : C(Time, Periodic ι L) :=
  ⟨fun u => periodicProject ι L (p u), by unfold periodicProject; fun_prop⟩

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_projPath : Continuous (projPath (ι := ι) L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, ι → ℝ) × Time =>
    fun i => ((z.1 z.2 i : ℝ) : AddCircle L.val))
  fun_prop

/-- Exit-killed potential weight of the projected path. -/
def weightF (L : Operators.Length) (G : Set (Periodic ι L)) (V : Periodic ι L → ℝ)
    (t : Duration) (p : C(Time, ι → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (pathWeight G V t (projPath L p))

omit [DecidableEq ι] in
theorem measurable_weightF (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Duration) : Measurable (weightF L G V t) :=
  ((HFKA.measurable_pathWeight G hG V hV M hbound t).comp
    continuous_projPath.measurable).ennreal_ofReal

omit [Fintype ι] [DecidableEq ι] in
theorem weightF_invariant (G : Set (Periodic ι L)) (V : Periodic ι L → ℝ) (t : Duration) :
    ProjInvariant L (weightF L G V t) := by
  intro p q h
  have he : projPath L p = projPath L q := ContinuousMap.ext h
  unfold weightF
  rw [he]

theorem coverE_weightF_eq_noise (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Duration) (x y : ι → ℝ) :
    coverE κ (weightF L G V t) t x y = ENNReal.ofReal
      (∫ noise, pathWeight G V t
        (HFKA.periodicBridgePath ι L κ t (WithLp.toLp 2 x) (WithLp.toLp 2 y) noise)
          ∂bridgeNoiseLaw ι) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by unfold bridgeNoiseLaw; infer_instance
  let F (noise : ι → Noise) : BridgeFamily ι := fun i => bridge (noise i)
  have hF : Measurable F := Measurable.of_eval fun i => measurable_bridge.comp (measurable_pi_apply i)
  have hmap : (bridgeNoiseLaw ι).map F = bridgeFamilyLaw ι :=
    Measure.pi_map_pi fun _ => measurable_bridge.aemeasurable
  unfold coverE
  rw [← hmap, lintegral_map (measurable_raw_functional κ
    (measurable_weightF G hG V hV M hbound t) t x y) hF]
  have he (noise : ι → Noise) :
      weightF L G V t (rawPath κ t x y (F noise)) =
        ENNReal.ofReal (pathWeight G V t
          (HFKA.periodicBridgePath ι L κ t (WithLp.toLp 2 x) (WithLp.toLp 2 y) noise)) := rfl
  simp_rw [he]
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · exact HFKA.bridgeWeight_integrable (bridgeNoiseLaw ι) G hG V hV M hbound t _
      (HFKA.measurable_periodicBridgePath ι L κ t _ _)
  · exact ae_of_all _ fun noise => HFKA.pathWeight_nonneg G V t _

theorem periodicMass_eq_latticeM (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Duration) (x y : Periodic ι L) :
    periodicMass ι L κ G V t x y =
      latticeM L κ (weightF L G V t) t (periodicRepresentative ι L x)
        (periodicRepresentative ι L y) := by
  unfold periodicMass latticeM
  apply tsum_congr
  intro k
  unfold coverM
  rw [coverE_weightF_eq_noise κ G hG V hV M hbound t]
  exact ENNReal.ofReal_mul (coverDensity_nonneg κ hκ t _ _)

attribute [local irreducible] periodicMass latticeM coverM

/-- Convolution of two weighted periodic masses, as a lattice sum of split weights. -/
theorem periodicMass_split_convolution (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V₁ : Periodic ι L → ℝ) (hV₁ : Measurable V₁) (M₁ : ℝ) (hb₁ : ∀ x, |V₁ x| ≤ M₁)
    (V₂ : Periodic ι L → ℝ) (hV₂ : Measurable V₂) (M₂ : ℝ) (hb₂ : ∀ x, |V₂ x| ≤ M₂)
    (s t : Duration) (x y : Periodic ι L) :
    (∫⁻ z, periodicMass ι L κ G V₁ s x z * periodicMass ι L κ G V₂ t z y ∂periodicLaw ι L) =
      latticeM L κ (splitF s t (weightF L G V₁ s) (weightF L G V₂ t)) (addDuration s t)
        (periodicRepresentative ι L x) (periodicRepresentative ι L y) := by
  rw [latticeM_convolution κ hκ (measurable_weightF G hG V₁ hV₁ M₁ hb₁ s)
    (measurable_weightF G hG V₂ hV₂ M₂ hb₂ t) (weightF_invariant G V₂ t)]
  have hs : Measurable (fun z : Periodic ι L => periodicMass ι L κ G V₁ s x z) :=
    (UFK18S.measurable_periodicMass ι L κ G hG V₁ hV₁ M₁ hb₁ s).comp
      (show Measurable (fun z : Periodic ι L => (x,z)) from
        measurable_const.prodMk measurable_id)
  have ht : Measurable (fun z : Periodic ι L => periodicMass ι L κ G V₂ t z y) :=
    (UFK18S.measurable_periodicMass ι L κ G hG V₂ hV₂ M₂ hb₂ t).comp
      (show Measurable (fun z : Periodic ι L => (z,y)) from
        measurable_id.prodMk measurable_const)
  rw [← cellLaw_project ι L]
  have hmap := lintegral_map (μ := cellLaw ι L)
    (f := fun z => periodicMass ι L κ G V₁ s x z * periodicMass ι L κ G V₂ t z y)
    (hs.mul ht) (show Measurable (periodicProject ι L) by unfold periodicProject; fun_prop)
  rw [hmap]
  apply lintegral_congr_ae
  filter_upwards [cellLaw_ae_mem ι L] with z hz
  rw [periodicMass_eq_latticeM κ hκ G hG V₁ hV₁ M₁ hb₁,
    periodicMass_eq_latticeM κ hκ G hG V₂ hV₂ M₂ hb₂, representative_project ι L hz]

end SFLean.Full.W.UFK19O
