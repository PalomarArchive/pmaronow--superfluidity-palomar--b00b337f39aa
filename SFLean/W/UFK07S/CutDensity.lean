module

public import SFLean.W.UFK07S.BridgeSplit
public import SFLean.W.PATH018.Density
public import SFLean.Full.Contrib.BHYP.Flat

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK07S
open SFLean.Full.Defs.Paths

def scalarDensity (a : ℝ) (t : Duration) (x y : ℝ) : ℝ :=
  (4*Real.pi*a*t.val)^(-1/2 : ℝ)*Real.exp (-(y-x)^2/(4*a*t.val))

theorem scalarDensity_pdf (a : ℝ) (ha : 0 < a) (t : Duration) (x y : ℝ) :
    scalarDensity a t x y = gaussianPDFReal x (Real.toNNReal (2*a*t.val)) y := by
  have ht := t.property
  unfold scalarDensity gaussianPDFReal
  rw [Real.coe_toNNReal _ (by positivity)]
  have he : 2*Real.pi*(2*a*t.val) = 4*Real.pi*a*t.val := by ring
  rw [he, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  congr 2 <;> ring

theorem scalarDensity_nonneg (a : ℝ) (ha : 0 < a) (t : Duration) (x y : ℝ) :
    0 ≤ scalarDensity a t x y := by
  have ht := t.property
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

def coverLaw (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ => Operators.realLebesgue)

def coverDensity {ι : Type} [Fintype ι] (κ : ι → ℝ) (t : Duration)
    (x y : ι → ℝ) : ℝ := ∏ i, scalarDensity (κ i) t (x i) (y i)

theorem coverDensity_nonneg {ι : Type} [Fintype ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Duration)
    (x y : ι → ℝ) : 0 ≤ coverDensity κ t x y :=
  Finset.prod_nonneg fun i _ => scalarDensity_nonneg _ (hκ i) _ _ _

theorem coverGaussian_density {ι : Type} [Fintype ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Duration) (x : ι → ℝ) :
    Measure.pi (fun i => gaussianReal (x i) (Real.toNNReal (2*κ i*t.val))) =
      (coverLaw ι).withDensity (fun y => ENNReal.ofReal (coverDensity κ t x y)) := by
  let : IsLocallyFiniteMeasure Operators.realLebesgue := by
    unfold Operators.realLebesgue
    infer_instance
  have hi (i : ι) : Integrable (scalarDensity (κ i) t (x i)) Operators.realLebesgue := by
    rw [show scalarDensity (κ i) t (x i) = gaussianPDFReal (x i) (Real.toNNReal (2*κ i*t.val))
      from funext fun y => scalarDensity_pdf _ (hκ i) t _ y]
    exact integrable_gaussianPDFReal _ _
  have he (i : ι) : gaussianReal (x i) (Real.toNNReal (2*κ i*t.val)) =
      Operators.realLebesgue.withDensity (fun y => ENNReal.ofReal (scalarDensity (κ i) t (x i) y)) := by
    rw [gaussianReal_of_var_ne_zero _ (ne_of_gt (Real.toNNReal_pos.mpr (by
      have hk := hκ i
      have ht := t.property
      positivity)))]
    congr 1
    funext y
    rw [gaussianPDF_def, scalarDensity_pdf _ (hκ i)]
  exact PATH018.pi_density_real (fun _ : ι => Operators.realLebesgue) _
    (fun i y => scalarDensity (κ i) t (x i) y) hi
    (fun i y => scalarDensity_nonneg _ (hκ i) _ _ _) he

def cutLaw {ι : Type} [Fintype ι] (κ : ι → ℝ) (s t : Duration) (x y : ι → ℝ) :
    Measure (ι → ℝ) :=
  (cutGaussian ι (PATH018.cutTime s t)).map (cutPosition κ s t x y)

theorem cutLaw_density {ι : Type} [Fintype ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (s t : Duration) (x y : ι → ℝ) :
    cutLaw κ s t x y = (coverLaw ι).withDensity
      (fun z => ENNReal.ofReal (coverDensity κ (PATH018.cutDuration s t) (cutMean s t x y) z)) := by
  let u := PATH018.cutTime s t
  let a (i : ι) := Real.sqrt (2*κ i*(s.val+t.val))
  let M := cutMean s t x y
  let v := Real.toNNReal (u.val-u.val^2)
  have hv : 0 ≤ u.val-u.val^2 := by nlinarith [u.property.1, u.property.2]
  have hvar (i : ι) : NNReal.mk (a i^2) (sq_nonneg _) * v =
      Real.toNNReal (2*κ i*(PATH018.cutDuration s t).val) := by
    apply NNReal.coe_injective
    have hi := hκ i
    have hs := s.property
    have ht := t.property
    dsimp only [a, v]
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv,
      Real.coe_toNNReal _ (by have hd := (PATH018.cutDuration s t).property; positivity),
      Real.sq_sqrt (by positivity)]
    dsimp only [u]
    rw [PATH018.cutTime_val]
    dsimp only [PATH018.cutDuration]
    field_simp [(add_pos s.property t.property).ne']
    <;> ring
  have hscalar (i : ι) : (gaussianReal 0 v).map (fun z => M i+a i*z) =
      gaussianReal (M i) (Real.toNNReal (2*κ i*(PATH018.cutDuration s t).val)) := by
    have h : HasLaw id (gaussianReal 0 v) (gaussianReal 0 v) :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    simpa only [mul_zero, add_zero, zero_add, id_eq, hvar] using
      (gaussianReal_const_add (gaussianReal_const_mul h (a i)) (M i)).map_eq
  change (Measure.pi (fun _ : ι => gaussianReal 0 v)).map
      (fun z i => M i+a i*z i) = _
  rw [Measure.pi_map_pi (fun i => (by fun_prop : Measurable (fun z : ℝ => M i+a i*z)).aemeasurable)]
  simp only [hscalar]
  exact coverGaussian_density κ hκ _ M

theorem scalarDensity_square (a : ℝ) (ha : 0 < a) (s t : Duration) (x z y : ℝ) :
    scalarDensity a (addDuration s t) x y *
      scalarDensity a (PATH018.cutDuration s t) (x+(PATH018.cutTime s t).val*(y-x)) z =
        scalarDensity a s x z * scalarDensity a t z y := by
  have hs := s.property
  have ht := t.property
  have hd := (PATH018.cutDuration s t).property
  have hnormal :
      (4*Real.pi*a*(s.val+t.val))^(-1/2 : ℝ) *
          (4*Real.pi*a*(PATH018.cutDuration s t).val)^(-1/2 : ℝ) =
      (4*Real.pi*a*s.val)^(-1/2 : ℝ)*(4*Real.pi*a*t.val)^(-1/2 : ℝ) := by
    rw [← Real.mul_rpow (by positivity : 0 ≤ 4*Real.pi*a*(s.val+t.val))
      (by positivity : 0 ≤ 4*Real.pi*a*(PATH018.cutDuration s t).val),
      ← Real.mul_rpow (by positivity : 0 ≤ 4*Real.pi*a*s.val) (by positivity : 0 ≤ 4*Real.pi*a*t.val)]
    congr 1
    dsimp only [PATH018.cutDuration]
    field_simp
    <;> ring
  have he : -(y-x)^2/(4*a*(s.val+t.val)) +
      -(z-(x+(PATH018.cutTime s t).val*(y-x)))^2/(4*a*(PATH018.cutDuration s t).val) =
        -(z-x)^2/(4*a*s.val) + -(y-z)^2/(4*a*t.val) := by
    rw [PATH018.cutTime_val]
    dsimp only [PATH018.cutDuration]
    field_simp
    <;> ring
  unfold scalarDensity
  dsimp only [addDuration]
  calc
    _ = ((4*Real.pi*a*(s.val+t.val))^(-1/2 : ℝ) *
        (4*Real.pi*a*(PATH018.cutDuration s t).val)^(-1/2 : ℝ)) *
        Real.exp (-(y-x)^2/(4*a*(s.val+t.val)) +
          -(z-(x+(PATH018.cutTime s t).val*(y-x)))^2/(4*a*(PATH018.cutDuration s t).val)) := by
      rw [Real.exp_add]
      ring
    _ = _ := by rw [hnormal, he, Real.exp_add]; ring

theorem coverDensity_square {ι : Type} [Fintype ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (s t : Duration) (x z y : ι → ℝ) :
    coverDensity κ (addDuration s t) x y *
      coverDensity κ (PATH018.cutDuration s t) (cutMean s t x y) z =
        coverDensity κ s x z * coverDensity κ t z y := by
  unfold coverDensity
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => scalarDensity_square (κ i) (hκ i) s t _ _ _

theorem weighted_cutLaw {ι : Type} [Fintype ι] (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (s t : Duration) (x y : ι → ℝ) :
    ENNReal.ofReal (coverDensity κ (addDuration s t) x y) • cutLaw κ s t x y =
      (coverLaw ι).withDensity
        (fun z => ENNReal.ofReal (coverDensity κ s x z)*ENNReal.ofReal (coverDensity κ t z y)) := by
  rw [cutLaw_density κ hκ, ← withDensity_smul]
  · congr 1
    funext z
    change ENNReal.ofReal (coverDensity κ (addDuration s t) x y) *
      ENNReal.ofReal (coverDensity κ (PATH018.cutDuration s t) (cutMean s t x y) z) = _
    rw [← ENNReal.ofReal_mul (coverDensity_nonneg _ hκ _ _ _),
      ← ENNReal.ofReal_mul (coverDensity_nonneg _ hκ _ _ _), coverDensity_square κ hκ]
  · unfold coverDensity scalarDensity
    fun_prop

end SFLean.Full.W.UFK07S
