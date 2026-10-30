module

public import SFLean.Full.Contrib.AFD.Dict
public import SFLean.W.ARM.Field
public import SFLean.W.F2SAN006.Support
public import SFLean.W.FOX011.KernelBounds
public import SFLean.W.THW018.CarrierDensity

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD08
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD
open SFLean.Full.Thermal.Energy

theorem timePotential_integrable {J : ℕ} (W : Defs.Paths.R3 → ℝ)
    (hW : Measurable W) (hb : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (x : Thermal.Slab.Path J) :
    Integrable (fun t : ℝ => ∑ i, W (x (Thermal.Slab.clampTime t) i))
      Thermal.Slab.timeLaw := by
  let : IsProbabilityMeasure Thermal.Slab.timeLaw := ⟨ARM.timeLaw_mass⟩
  have hm : Measurable (fun t : ℝ => ∑ i, W (x (Thermal.Slab.clampTime t) i)) := by
    apply Finset.measurable_sum
    intro i _
    apply hW.comp
    exact (by unfold Thermal.Slab.clampTime; fun_prop :
      Continuous (fun t : ℝ => x (Thermal.Slab.clampTime t) i)).measurable
  apply (integrable_const (J : ℝ)).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => (hb _).1)]
  calc
    _ ≤ ∑ _i : Fin J, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hb _).2
    _ = _ := by simp

theorem measurable_timePotential {J : ℕ} (W : Defs.Paths.R3 → ℝ)
    (hW : Measurable W) (hb : ∀ x, 0 ≤ W x ∧ W x ≤ 1) :
    Measurable (Thermal.Slab.timePotential (N := J) W) := by
  let : IsProbabilityMeasure Thermal.Slab.timeLaw := ⟨ARM.timeLaw_mass⟩
  have hm : Measurable (fun p : Thermal.Slab.Path J × ℝ =>
      ∑ i, W (p.1 (Thermal.Slab.clampTime p.2) i)) := by
    apply Finset.measurable_sum
    intro i _
    apply hW.comp
    exact (by unfold Thermal.Slab.clampTime; fun_prop :
      Continuous (fun p : Thermal.Slab.Path J × ℝ =>
        p.1 (Thermal.Slab.clampTime p.2) i)).measurable
  have he : Thermal.Slab.timePotential (N := J) W = fun x =>
      ∫ t, ∑ i, W (x (Thermal.Slab.clampTime t) i) ∂Thermal.Slab.timeLaw := by
    funext x
    exact ite_eq_left (timePotential_integrable W hW hb x)
  rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_fieldKernel (g : Thermal.Slab.Geometry) (J : ℕ) (r t : ℝ)
    (hg : IsOpen (Thermal.Slab.physicalRegion g)) (W : Defs.Paths.R3 → ℝ)
    (hW : Measurable W) (hb : ∀ x, 0 ≤ W x ∧ W x ≤ 1) :
    Measurable (fun p : Defs.Paths.Start J × Defs.Paths.Start J =>
      Thermal.Slab.fieldKernel g J r t W p.1 p.2) := by
  have hs := (F2SAN006.survival_open g J r hg).measurableSet
  have hw : Measurable (fun x : Thermal.Slab.Path J =>
      ENNReal.ofReal (Real.exp (t * Thermal.Slab.timePotential W x))) :=
    (measurable_const.mul (measurable_timePotential W hW hb)).exp.ennreal_ofReal
  have he (X Y : Defs.Paths.Start J) :
      Thermal.Slab.fieldKernel g J r t W X Y = ∫⁻ x,
        (Thermal.Slab.survival g J r).indicator
          (fun x => ENNReal.ofReal (Real.exp (t * Thermal.Slab.timePotential W x))) x
        ∂Thermal.Slab.freeBridge g J t X Y := (lintegral_indicator hs _).symm
  simp_rw [he]
  exact (Measure.measurable_lintegral (hw.indicator hs)).comp
    (F2SAN006.measurable_freeBridge g J t)

theorem fieldKernel_le (g : Thermal.Slab.Geometry) (J : ℕ) (r t : ℝ)
    (ht : 0 ≤ t) (W : Defs.Paths.R3 → ℝ) (hb : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (X Y : Defs.Paths.Start J) :
    Thermal.Slab.fieldKernel g J r t W X Y ≤
      ENNReal.ofReal (Real.exp (t * J)) * Thermal.Slab.freeBridge g J t X Y univ := by
  calc
    _ ≤ ∫⁻ _x in Thermal.Slab.survival g J r,
        ENNReal.ofReal (Real.exp (t * J)) ∂Thermal.Slab.freeBridge g J t X Y := by
      apply lintegral_mono
      intro x
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (ARM.timePotential_bounds W hb x).2 ht))
    _ = ENNReal.ofReal (Real.exp (t * J)) *
        Thermal.Slab.freeBridge g J t X Y (Thermal.Slab.survival g J r) := by simp
    _ ≤ _ := mul_le_mul_right (measure_mono (subset_univ _)) _

theorem freeBridge_torus_mass (L : Defs.Paths.Length) (J : ℕ) (t : ℝ)
    (X Y : Defs.Paths.Start J) :
    Thermal.Slab.freeBridge (.torus L) J t X Y univ =
      Defs.Paths.torusBridge J L (Thermal.Slab.duration t) X Y univ := by
  simp only [Thermal.Slab.freeBridge, Defs.Paths.torusBridge,
    Measure.sum_apply _ MeasurableSet.univ,
    Measure.map_apply (SLW019.continuous_projectedPath J L).measurable MeasurableSet.univ,
    preimage_univ]

theorem fieldKernel_torus_bound (L : Defs.Paths.Length) (J : ℕ) (r t : ℝ)
    (ht : 0 ≤ t) (W : Defs.Paths.R3 → ℝ) (hb : ∀ x, 0 ≤ W x ∧ W x ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ X Y, Thermal.Slab.fieldKernel (.torus L) J r t W X Y ≤
      ENNReal.ofReal B := by
  obtain ⟨C, hC, hc⟩ := FOX011.torusBridge_uniform_bound J L (Thermal.Slab.duration t)
  refine ⟨Real.exp (t * J) * C, mul_pos (Real.exp_pos _) hC, fun X Y => ?_⟩
  apply (fieldKernel_le (.torus L) J r t ht W hb X Y).trans
  rw [freeBridge_torus_mass, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right (hc X Y) _

theorem fieldKernel_zero_right (g : Thermal.Slab.Geometry) (J : ℕ) (r t : ℝ)
    (W : Defs.Paths.R3 → ℝ) (X Y : Defs.Paths.Start J)
    (hY : Y ∉ Thermal.Slab.allowed g J r) :
    Thermal.Slab.fieldKernel g J r t W X Y = 0 := by
  have hz := F2SAN006.labelled_zero_right g J r t X Y hY
  have hr : (Thermal.Slab.freeBridge g J t X Y).restrict
      (Thermal.Slab.survival g J r) = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    simpa only [Measure.restrict_apply_univ, Thermal.Slab.labelledKernel] using hz
  unfold Thermal.Slab.fieldKernel
  rw [hr, lintegral_zero_measure]

theorem halfWeight_permute (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (X Y : Config J) (τ : Equiv.Perm (Fin J)) :
    halfWeight q J W X (fun i => Y (τ i)) = halfWeight q J W X Y := by
  unfold halfWeight
  exact congrArg (fun z : ℝ≥0∞ => (J.factorial : ℝ≥0∞)⁻¹ * z)
    (Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ => Thermal.Slab.fieldKernel (SUPT.native q).geometry J
        (Thermal.Slab.radius (SUPT.native q)) (Thermal.Slab.beta (SUPT.native q) / 2) W
        (configEquiv J X) (fun i => configEquiv J Y (σ i))))

theorem measurable_halfWeight (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) :
    Measurable (fun p : Config J × Config J => halfWeight q J W p.1 p.2) := by
  unfold halfWeight
  exact (Finset.measurable_sum Finset.univ (fun (π : Equiv.Perm (Fin J)) _ =>
    (measurable_fieldKernel (SUPT.native q).geometry J
      (Thermal.Slab.radius (SUPT.native q)) (Thermal.Slab.beta (SUPT.native q) / 2)
      isOpen_univ W hW.1 hW.2.1).comp
      (f := fun p : Config J × Config J =>
        (configEquiv J p.1, fun i => configEquiv J p.2 (π i)))
      (((configEquiv J).measurable.comp measurable_fst).prodMk
        (Measurable.of_eval fun i =>
          ((measurable_pi_apply (π i)).comp (configEquiv J).measurable).comp measurable_snd))))
      |>.const_mul ((J.factorial : ℝ≥0∞)⁻¹)

theorem halfWeight_bound (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) :
    ∃ B : ℝ, 0 < B ∧ ∀ X Y, halfWeight q J W X Y ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB, hb⟩ := fieldKernel_torus_bound (SUPT.length q) J
    (Thermal.Slab.radius (SUPT.native q)) (Thermal.Slab.beta (SUPT.native q) / 2)
    (by exact (div_pos (inv_pos.mpr q.T.property) (by norm_num)).le) W hW.2.1
  refine ⟨B, hB, fun X Y => ?_⟩
  unfold halfWeight
  calc
    _ ≤ (J.factorial : ℝ≥0∞)⁻¹ * ∑ _π : Equiv.Perm (Fin J), ENNReal.ofReal B :=
      mul_le_mul_right (Finset.sum_le_sum fun π _ => hb _ _) _
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_perm, Fintype.card_fin]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero J)
        (by simp), one_mul]

theorem halfWeight_ne_top (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) (X Y : Config J) :
    halfWeight q J W X Y ≠ ⊤ := by
  obtain ⟨B, _, hb⟩ := halfWeight_bound q J W hW
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb X Y)

end SFLean.Full.W.AFD08
