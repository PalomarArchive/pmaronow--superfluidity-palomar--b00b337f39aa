module

public import SFLean.W.UFK22O.MarkedSplit
public import SFLean.W.UFK07S.Dictionary

@[expose] public section

/-! The periodic zero-field bridge mass marked by a nonnegative weight at one time,
and its convolution formula at the cut time. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.UFK22O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths SFLean.Full.W.UFK07S

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

/-- Survival-weighted bridge expectation of `W` at time `u`, for lifted endpoints. -/
def markedExpectation (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (G : Set (Periodic ι L)) (W : Periodic ι L → ℝ) (t : Duration) (u : Time)
    (X Y : Euclidean ι) : ℝ :=
  ∫ noise, pathWeight G (fun _ => 0) t (HFKA.periodicBridgePath ι L κ t X Y noise) *
    W (HFKA.periodicBridgePath ι L κ t X Y noise u) ∂bridgeNoiseLaw ι

def liftPoint (ι : Type) (L : Operators.Length) (y : Periodic ι L) (k : ι → ℤ) : Euclidean ι :=
  WithLp.toLp 2 (fun i => periodicRepresentative ι L y i + L.val * (k i : ℝ))

def basePoint (ι : Type) (L : Operators.Length) (x : Periodic ι L) : Euclidean ι :=
  WithLp.toLp 2 (periodicRepresentative ι L x)

/-- The marked mass, summing every endpoint lift with its Gaussian weight. -/
def markedMass (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (G : Set (Periodic ι L)) (W : Periodic ι L → ℝ) (t : Duration) (u : Time)
    (x y : Periodic ι L) : ℝ≥0∞ :=
  ∑' k : ι → ℤ, ENNReal.ofReal (gaussianDensity ι κ t (basePoint ι L x) (liftPoint ι L y k) *
    markedExpectation ι L κ G W t u (basePoint ι L x) (liftPoint ι L y k))

theorem measurable_markedIntegrand (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (W : Periodic ι L → ℝ) (hW : Measurable W) (t : Duration) :
    Measurable (fun z : ((Euclidean ι × Euclidean ι) × Time) × (ι → Noise) =>
      pathWeight G (fun _ => 0) t (HFKA.periodicBridgePath ι L κ t z.1.1.1 z.1.1.2 z.2) *
        W (HFKA.periodicBridgePath ι L κ t z.1.1.1 z.1.1.2 z.2 z.1.2)) := by
  have hpath : Measurable (fun z : ((Euclidean ι × Euclidean ι) × Time) × (ι → Noise) =>
      HFKA.periodicBridgePath ι L κ t z.1.1.1 z.1.1.2 z.2) :=
    (HFKA06.measurable_periodicBridgePath_joint ι L κ t).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hw := (HFKA.measurable_pathWeight G hG (fun _ => 0) measurable_const 0
    (by intro _; simp) t).comp hpath
  have hev : Measurable (fun z : ((Euclidean ι × Euclidean ι) × Time) × (ι → Noise) =>
      HFKA.periodicBridgePath ι L κ t z.1.1.1 z.1.1.2 z.2 z.1.2) :=
    ((by fun_prop : Continuous (fun q : C(Time, Periodic ι L) × Time => q.1 q.2)).measurable).comp
      (hpath.prodMk (measurable_snd.comp measurable_fst))
  exact hw.mul (hW.comp hev)

omit [Fintype ι] [DecidableEq ι] in
theorem markedIntegrand_bound (G : Set (Periodic ι L)) (W : Periodic ι L → ℝ)
    (hW0 : ∀ z, 0 ≤ W z) (C : ℝ) (hC : ∀ z, W z ≤ C) (t : Duration)
    (p : Time → Periodic ι L) (u : Time) :
    0 ≤ pathWeight G (fun _ => 0) t p * W (p u) ∧
      pathWeight G (fun _ => 0) t p * W (p u) ≤ pathWeight G (fun _ => 0) t p * C := by
  have h0 := HFKA.pathWeight_nonneg G (fun _ => 0) t p
  exact ⟨mul_nonneg h0 (hW0 _), mul_le_mul_of_nonneg_left (hC _) h0⟩

omit [Fintype ι] [DecidableEq ι] in
theorem pathWeight_zero_le_one (G : Set (Periodic ι L)) (t : Duration)
    (p : Time → Periodic ι L) : pathWeight G (fun _ => 0) t p ≤ 1 := by
  rw [HFKA.pathWeight_zero]
  split <;> norm_num

theorem markedExpectation_integrable (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (W : Periodic ι L → ℝ) (hW : Measurable W) (C : ℝ) (hC : ∀ z, |W z| ≤ C)
    (t : Duration) (u : Time) (X Y : Euclidean ι) :
    Integrable (fun noise => pathWeight G (fun _ => 0) t
      (HFKA.periodicBridgePath ι L κ t X Y noise) *
        W (HFKA.periodicBridgePath ι L κ t X Y noise u)) (bridgeNoiseLaw ι) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  have hm : Measurable (fun noise => pathWeight G (fun _ => 0) t
      (HFKA.periodicBridgePath ι L κ t X Y noise) *
        W (HFKA.periodicBridgePath ι L κ t X Y noise u)) := by
    have hp := HFKA.measurable_periodicBridgePath ι L κ t X Y
    have hw : Measurable (fun noise => pathWeight G (fun _ => 0) t
        (HFKA.periodicBridgePath ι L κ t X Y noise)) :=
      (HFKA.measurable_pathWeight G hG (fun _ => 0) measurable_const 0
        (by intro _; simp) t).comp hp
    have hev : Measurable (fun noise => HFKA.periodicBridgePath ι L κ t X Y noise u) :=
      (continuous_eval_const u).measurable.comp hp
    exact hw.mul (hW.comp hev)
  apply (integrable_const C).mono' hm.aestronglyMeasurable
  refine Eventually.of_forall fun noise => ?_
  have hb : ∀ p : C(Time, Periodic ι L),
      ‖pathWeight G (fun _ => 0) t p * W (p u)‖ ≤ C := by
    intro p
    have h0 := HFKA.pathWeight_nonneg G (fun _ => 0) t p
    have h1 := pathWeight_zero_le_one G t p
    have hc := hC (p u)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
    calc pathWeight G (fun _ => 0) t p * |W (p u)| ≤ 1 * C :=
          mul_le_mul h1 hc (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  exact hb (HFKA.periodicBridgePath ι L κ t X Y noise)

theorem coverMarkedExpectation_eq_noise (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (W : Periodic ι L → ℝ) (hW : Measurable W) (hW0 : ∀ z, 0 ≤ W z) (C : ℝ)
    (hC : ∀ z, W z ≤ C) (t : Duration) (u : Time) (x y : ι → ℝ) :
    coverMarkedExpectation κ (coverDomain L G)
      (fun z => ENNReal.ofReal (W (periodicProject ι L z))) t u x y =
      ENNReal.ofReal (markedExpectation ι L κ G W t u (WithLp.toLp 2 x) (WithLp.toLp 2 y)) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by unfold bridgeNoiseLaw; infer_instance
  let F (noise : ι → Noise) : BridgeFamily ι := fun i => bridge (noise i)
  have hF : Measurable F := Measurable.of_eval fun i =>
    measurable_bridge.comp (measurable_pi_apply i)
  have hmap : (bridgeNoiseLaw ι).map F = bridgeFamilyLaw ι :=
    Measure.pi_map_pi fun _ => measurable_bridge.aemeasurable
  have hproj : Measurable (periodicProject ι L) := by unfold periodicProject; fun_prop
  have hraw : Measurable (rawPath κ t x y) := (continuous_rawPath κ t).measurable.comp
    (show Measurable (fun b : BridgeFamily ι => ((x,y),b)) from
      measurable_const.prodMk measurable_id)
  have hint : Measurable (fun b : BridgeFamily ι =>
      survival (coverDomain L G) (rawPath κ t x y b) *
        ENNReal.ofReal (W (periodicProject ι L (rawPath κ t x y b u)))) :=
    (measurable_raw_survival κ _ (coverDomain_open hG) t x y).mul
      ((hW.comp (hproj.comp ((continuous_eval_const u).measurable.comp hraw))).ennreal_ofReal)
  unfold coverMarkedExpectation
  rw [← hmap, lintegral_map hint hF]
  have he (noise : ι → Noise) :
      survival (coverDomain L G) (rawPath κ t x y (F noise)) *
        ENNReal.ofReal (W (periodicProject ι L (rawPath κ t x y (F noise) u))) =
      ENNReal.ofReal (pathWeight G (fun _ => 0) t
          (HFKA.periodicBridgePath ι L κ t (WithLp.toLp 2 x) (WithLp.toLp 2 y) noise) *
        W (HFKA.periodicBridgePath ι L κ t (WithLp.toLp 2 x) (WithLp.toLp 2 y) noise u)) := by
    rw [ENNReal.ofReal_mul (HFKA.pathWeight_nonneg _ _ _ _)]
    congr 1
    unfold survival pathWeight
    simp only [integral_zero, mul_zero, Real.exp_zero]
    change (if ∀ u, periodicProject ι L (rawPath κ t x y (F noise) u) ∈ G then 1 else 0) =
      ENNReal.ofReal (if ∀ u, periodicProject ι L (rawPath κ t x y (F noise) u) ∈ G
        then (1 : ℝ) else 0)
    split_ifs <;> simp only [ENNReal.ofReal_one, ENNReal.ofReal_zero]
  simp_rw [he]
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · exact markedExpectation_integrable κ G hG W hW C
      (fun z => by rw [abs_of_nonneg (hW0 z)]; exact hC z) t u _ _
  · exact ae_of_all _ fun noise => (markedIntegrand_bound G W hW0 C hC t _ u).1

theorem markedMass_eq_latticeMarked (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (W : Periodic ι L → ℝ) (hW : Measurable W) (hW0 : ∀ z, 0 ≤ W z) (C : ℝ)
    (hC : ∀ z, W z ≤ C) (t : Duration) (u : Time) (x y : Periodic ι L) :
    markedMass ι L κ G W t u x y =
      latticeMarked L κ G (fun z => ENNReal.ofReal (W z)) t u
        (periodicRepresentative ι L x) (periodicRepresentative ι L y) := by
  unfold markedMass latticeMarked
  apply tsum_congr
  intro k
  unfold coverMarkedMass
  rw [coverMarkedExpectation_eq_noise κ G hG W hW hW0 C hC,
    ← ENNReal.ofReal_mul (coverDensity_nonneg κ hκ t _ _)]
  rfl

attribute [local irreducible] periodicMass latticeSum latticeMarked

theorem markedMass_convolution (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (W : Periodic ι L → ℝ) (hW : Measurable W) (hW0 : ∀ z, 0 ≤ W z) (C : ℝ)
    (hC : ∀ z, W z ≤ C) (s t : Duration) (x y : Periodic ι L) :
    markedMass ι L κ G W (addDuration s t) (PATH018.cutTime s t) x y =
      ∫⁻ z, periodicMass ι L κ G (fun _ => 0) s x z * ENNReal.ofReal (W z) *
        periodicMass ι L κ G (fun _ => 0) t z y ∂periodicLaw ι L := by
  rw [markedMass_eq_latticeMarked κ hκ G hG W hW hW0 C hC,
    latticeMarked_convolution κ hκ G hG _ hW.ennreal_ofReal s t]
  have hs : Measurable (fun z : Periodic ι L => periodicMass ι L κ G (fun _ => 0) s x z) :=
    (HFKA06.measurable_periodicMass_zero ι L κ G hG s).comp
      (show Measurable (fun z : Periodic ι L => (x,z)) from
        measurable_const.prodMk measurable_id)
  have ht : Measurable (fun z : Periodic ι L => periodicMass ι L κ G (fun _ => 0) t z y) :=
    (HFKA06.measurable_periodicMass_zero ι L κ G hG t).comp
      (show Measurable (fun z : Periodic ι L => (z,y)) from
        measurable_id.prodMk measurable_const)
  rw [← cellLaw_project ι L]
  have hmap := lintegral_map (μ := cellLaw ι L)
    (f := fun z => periodicMass ι L κ G (fun _ => 0) s x z * ENNReal.ofReal (W z) *
      periodicMass ι L κ G (fun _ => 0) t z y)
    ((hs.mul hW.ennreal_ofReal).mul ht)
    (show Measurable (periodicProject ι L) by unfold periodicProject; fun_prop)
  rw [hmap]
  apply lintegral_congr_ae
  filter_upwards [cellLaw_ae_mem ι L] with z hz
  rw [periodicMass_eq_latticeSum κ hκ G hG,
    periodicMass_eq_latticeSum κ hκ G hG, representative_project ι L hz]

end SFLean.Full.W.UFK22O
