module

public import SFLean.W.UFK07S.Close

@[expose] public section

/-! Gaussian-endpoint representation of the literal periodic zero-potential kernel.

For a positive duration the lattice-summed bridge mass, integrated against the cell law,
is rewritten as an expectation over a standard Gaussian endpoint coordinate and the
Gaussian-series bridge family.  The sample space and the survival weight are defined for
every real time, so that the small-time limit can be taken by dominated convergence. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK08O

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths SFLean.Full.W.UFK07S

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

attribute [local irreducible] periodicMass coverKilledMass coverExpectation latticeSum

/-- Standard Gaussian endpoint coordinates. -/
def stdGauss (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

theorem stdGauss_probability (ι : Type) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

/-- Endpoint lift after physical time `t`, with coordinate variance `2 κ i t`. -/
def shiftPoint (κ : ι → ℝ) (t : ℝ) (X z : ι → ℝ) : ι → ℝ :=
  fun i => X i + Real.sqrt (2 * κ i * t) * z i

/-- The bridge path from `X` to `shiftPoint κ t X z`, defined for every real `t`. -/
def liftPath (κ : ι → ℝ) (t : ℝ) (X z : ι → ℝ) (b : BridgeFamily ι) : C(Time, ι → ℝ) :=
  ⟨fun u i => X i + Real.sqrt (2 * κ i * t) * (u.val * z i + b i u), by fun_prop⟩

theorem rawPath_shift (κ : ι → ℝ) (t : Duration) (X z : ι → ℝ) (b : BridgeFamily ι) :
    rawPath κ t X (shiftPoint κ t.val X z) b = liftPath κ t.val X z b := by
  ext u i
  simp only [rawPath, liftPath, shiftPoint, ContinuousMap.coe_mk]
  ring

theorem continuous_liftPath (κ : ι → ℝ) (t : ℝ) :
    Continuous (fun p : (ι → ℝ) × ((ι → ℝ) × BridgeFamily ι) =>
      liftPath κ t p.1 p.2.1 p.2.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : ((ι → ℝ) × ((ι → ℝ) × BridgeFamily ι)) × Time =>
    fun i => q.1.1 i + Real.sqrt (2 * κ i * t) * (q.2.val * q.1.2.1 i + q.1.2.2 i q.2))
  fun_prop

theorem continuous_shiftPoint (κ : ι → ℝ) (t : ℝ) :
    Continuous (fun p : (ι → ℝ) × (ι → ℝ) => shiftPoint κ t p.1 p.2) := by
  unfold shiftPoint
  fun_prop

theorem gaussian_shift (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Duration) (X : ι → ℝ) :
    (stdGauss ι).map (shiftPoint κ t.val X) =
      Measure.pi (fun i => gaussianReal (X i) (Real.toNNReal (2 * κ i * t.val))) := by
  have hcoord (i : ι) :
      (gaussianReal 0 1).map (fun z : ℝ => X i + Real.sqrt (2 * κ i * t.val) * z) =
        gaussianReal (X i) (Real.toNNReal (2 * κ i * t.val)) := by
    have hpos : 0 ≤ 2 * κ i * t.val := by
      have := hκ i
      have := t.property
      positivity
    have hc : (fun z : ℝ => X i + Real.sqrt (2 * κ i * t.val) * z) =
        (fun z => z + X i) ∘ (fun z => Real.sqrt (2 * κ i * t.val) * z) := by
      funext z
      simp only [Function.comp_apply]
      ring
    rw [hc, ← Measure.map_map (measurable_add_const _) (measurable_const_mul _),
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · ring
    · ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one]
      rw [Real.sq_sqrt hpos, Real.coe_toNNReal _ hpos]
  haveI : ∀ i, SigmaFinite ((gaussianReal 0 1).map
      (fun z : ℝ => X i + Real.sqrt (2 * κ i * t.val) * z)) := fun i => by
    rw [hcoord i]
    infer_instance
  have hm := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1)
    (f := fun i (z : ℝ) => X i + Real.sqrt (2 * κ i * t.val) * z)
    (fun i => by fun_prop)
  unfold stdGauss
  rw [show shiftPoint κ t.val X =
    (fun z i => X i + Real.sqrt (2 * κ i * t.val) * z i) from rfl, hm]
  simp_rw [hcoord]

theorem measurable_project : Measurable (periodicProject ι L) := by
  unfold periodicProject
  fun_prop

/-- Per-start identity: the row of the literal mass is the Gaussian-endpoint bridge average. -/
theorem lintegral_mass (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (t : Duration) (x : Periodic ι L) (h : Periodic ι L → ℝ≥0∞)
    (hh : Measurable h) :
    ∫⁻ y, periodicMass ι L κ G (fun _ => 0) t x y * h y ∂periodicLaw ι L =
      ∫⁻ q, survival (coverDomain L G)
          (liftPath κ t.val (periodicRepresentative ι L x) q.1 q.2) *
        h (periodicProject ι L (shiftPoint κ t.val (periodicRepresentative ι L x) q.1))
          ∂((stdGauss ι).prod (bridgeFamilyLaw ι)) := by
  letI := stdGauss_probability ι
  letI := bridgeFamily_probability ι
  set X := periodicRepresentative ι L x with hX
  have hproj : Measurable (periodicProject ι L) := measurable_project
  have hmass : Measurable (fun y => periodicMass ι L κ G (fun _ => 0) t x y) :=
    (HFKA06.measurable_periodicMass_zero ι L κ G hG t).comp
      (measurable_const.prodMk measurable_id)
  have hcover : Measurable (fun Y : ι → ℝ =>
      coverKilledMass κ (coverDomain L G) t X Y * h (periodicProject ι L Y)) :=
    ((measurable_coverKilledMass κ _ (coverDomain_open hG) t).comp
      (measurable_const.prodMk measurable_id)).mul (hh.comp hproj)
  have hexp : Measurable (fun Y : ι → ℝ => coverExpectation κ (coverDomain L G) t X Y) :=
    (measurable_coverExpectation κ _ (coverDomain_open hG) t).comp
      (measurable_const.prodMk measurable_id)
  have hdens : Measurable (fun Y : ι → ℝ => ENNReal.ofReal (coverDensity κ t X Y)) := by
    unfold coverDensity scalarDensity
    fun_prop
  have hlift (k : ι → ℤ) : Measurable (fun Y : ι → ℝ => liftEndpoint ι L Y k) := by
    unfold liftEndpoint
    fun_prop
  have hshift : Measurable (shiftPoint κ t.val X) :=
    (continuous_shiftPoint κ t.val).measurable.comp (measurable_const.prodMk measurable_id)
  have hsurv : Measurable (fun q : (ι → ℝ) × BridgeFamily ι =>
      survival (coverDomain L G) (liftPath κ t.val X q.1 q.2) *
        h (periodicProject ι L (shiftPoint κ t.val X q.1))) :=
    ((measurable_survival _ (coverDomain_open hG)).comp
      ((continuous_liftPath κ t.val).measurable.comp
        (measurable_const.prodMk measurable_id))).mul
      (hh.comp (hproj.comp (hshift.comp measurable_fst)))
  calc ∫⁻ y, periodicMass ι L κ G (fun _ => 0) t x y * h y ∂periodicLaw ι L
      = ∫⁻ Y, periodicMass ι L κ G (fun _ => 0) t x (periodicProject ι L Y) *
          h (periodicProject ι L Y) ∂cellLaw ι L := by
        have hmh : Measurable (fun y => periodicMass ι L κ G (fun _ => 0) t x y * h y) :=
          hmass.mul hh
        rw [← cellLaw_project ι L, lintegral_map hmh hproj]
    _ = ∫⁻ Y, ∑' k : ι → ℤ, coverKilledMass κ (coverDomain L G) t X (liftEndpoint ι L Y k) *
          h (periodicProject ι L (liftEndpoint ι L Y k)) ∂cellLaw ι L := by
        apply lintegral_congr_ae
        filter_upwards [cellLaw_ae_mem ι L] with Y hY
        rw [periodicMass_eq_latticeSum κ hκ G hG, representative_project ι L hY]
        unfold latticeSum
        rw [← ENNReal.tsum_mul_right]
        simp only [project_lift]
        rfl
    _ = ∑' k : ι → ℤ, ∫⁻ Y, coverKilledMass κ (coverDomain L G) t X (liftEndpoint ι L Y k) *
          h (periodicProject ι L (liftEndpoint ι L Y k)) ∂cellLaw ι L :=
        lintegral_tsum fun k => (hcover.comp (hlift k)).aemeasurable
    _ = ∫⁻ Y, coverKilledMass κ (coverDomain L G) t X Y * h (periodicProject ι L Y)
          ∂coverLaw ι :=
        (lintegral_cover_tiling ι L _ hcover).symm
    _ = ∫⁻ Y, coverExpectation κ (coverDomain L G) t X Y * h (periodicProject ι L Y)
          ∂(Measure.pi (fun i => gaussianReal (X i) (Real.toNNReal (2 * κ i * t.val)))) := by
        have heh : Measurable (fun Y : ι → ℝ =>
            coverExpectation κ (coverDomain L G) t X Y * h (periodicProject ι L Y)) :=
          hexp.mul (hh.comp hproj)
        rw [coverGaussian_density κ hκ t X,
          lintegral_withDensity_eq_lintegral_mul _ hdens heh]
        apply lintegral_congr
        intro Y
        simp only [Pi.mul_apply, coverKilledMass, mul_assoc]
    _ = ∫⁻ z, coverExpectation κ (coverDomain L G) t X (shiftPoint κ t.val X z) *
          h (periodicProject ι L (shiftPoint κ t.val X z)) ∂stdGauss ι := by
        have heh : Measurable (fun Y : ι → ℝ =>
            coverExpectation κ (coverDomain L G) t X Y * h (periodicProject ι L Y)) :=
          hexp.mul (hh.comp hproj)
        rw [← gaussian_shift κ hκ t X, lintegral_map heh hshift]
    _ = ∫⁻ z, ∫⁻ b, survival (coverDomain L G) (liftPath κ t.val X z b) *
          h (periodicProject ι L (shiftPoint κ t.val X z)) ∂bridgeFamilyLaw ι ∂stdGauss ι := by
        apply lintegral_congr
        intro z
        have hb : Measurable (fun b : BridgeFamily ι =>
            survival (coverDomain L G) (liftPath κ t.val X z b)) :=
          (measurable_survival _ (coverDomain_open hG)).comp
            ((continuous_liftPath κ t.val).measurable.comp
              (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        unfold coverExpectation
        simp only [rawPath_shift]
        rw [lintegral_mul_const _ hb]
    _ = _ := (lintegral_prod _ hsurv.aemeasurable).symm

end SFLean.Full.W.UFK08O
