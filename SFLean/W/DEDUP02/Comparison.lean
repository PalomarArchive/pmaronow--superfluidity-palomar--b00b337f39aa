module

public import SFLean.Full.Contrib.DEDUP02.ContainerHeat
public import SFLean.W.ARM04.HeatComparison
public import SFLean.W.OPW037.ContainerHeatMajorant
public import SFLean.W.OPW038.HeatComparison

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.DEDUP02
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.DEDUP02

theorem heatWeight_eq_operators (T : ℝ) (E : EReal) :
    heatWeight T E = SFLean.Full.Operators.heatWeight T⁻¹ E := by
  simp only [heatWeight, SFLean.Full.Operators.heatWeight, div_eq_mul_inv,
    mul_neg, mul_comm]

theorem heatSum_eq_operators {g : Geometry} {j : ℕ}
    (D : Set (Jet g j)) (q : Jet g j → ℝ) (T : ℝ) :
    (∑' k, heatWeight T (minmaxOn D q k)) =
      SFLean.Full.Operators.heatSum Prod.fst D q T⁻¹ := by
  unfold SFLean.Full.Operators.heatSum
  apply tsum_congr
  intro k
  exact heatWeight_eq_operators T (minmaxOn D q k)

theorem oneParticle_formDomain_eq (g : Geometry) (r : ℝ) (O : Set Point) (b : Bool) :
    formDomain g r 1 O b = formDomain g 0 1 O true := by
  have hs (f : Config 1 → ℂ) : symmetric 1 f := by
    intro π X
    apply congrArg f
    funext i
    exact congrArg X (Subsingleton.elim _ _)
  have ha : allowed g r 1 O = allowed g 0 1 O := by
    ext X
    simp [allowed]
  unfold formDomain
  congr 1
  ext u
  constructor
  · rintro ⟨f, hf, hp, hc, hsu, _, hfl, hfd, hu⟩
    exact ⟨f, hf, hp, hc, ha ▸ hsu, fun _ => hs f, hfl, hfd, hu⟩
  · rintro ⟨f, hf, hp, hc, hsu, _, hfl, hfd, hu⟩
    exact ⟨f, hf, hp, hc, ha.symm ▸ hsu, fun _ => hs f, hfl, hfd, hu⟩

theorem freeContainerHeat_one_eq_ideal (U : Set Point) (T : ℝ) :
    freeContainerHeat U 1 T = idealHeatSum (.container U) univ 1 T := by
  unfold freeContainerHeat idealHeatSum
  simp_rw [oneParticle_formDomain_eq, one_mul]

theorem ContainerOneParticleHeatStatement_of_oneParticle
    (h : SFLean.Full.Fix2.THM1.OneParticleHeatStatementV2) :
    ContainerOneParticleHeatStatement := by
  obtain ⟨C, hC, hheat⟩ := h 1 zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro U hU T hT
  have hv : pointLaw (.container U) (physicalRegion (.container U) ∩ univ) ≠ ⊤ := by
    simpa only [pointLaw, physicalRegion, inter_univ] using hU.1.2.2.2.2
  have hb := hheat zero_lt_one (.container U) hU univ isOpen_univ hv
    T⁻¹ (inv_pos.mpr hT)
  have hp : Real.rpow T⁻¹ (-3/2 : ℝ) = Real.rpow T (3/2 : ℝ) := by
    change (T⁻¹ : ℝ) ^ (-3/2 : ℝ) = T ^ (3/2 : ℝ)
    rw [show (-3/2 : ℝ) = -(3/2 : ℝ) by norm_num,
      Real.rpow_neg_eq_inv_rpow, inv_inv]
  rw [freeContainerHeat_one_eq_ideal]
  simpa only [idealHeatSum, regionSize, pointLaw, physicalRegion,
    inter_univ, zeroMode, zero_add, inv_inv, hp] using hb

/-- Enlarging a native form domain increases its positive-temperature heat sum. -/
theorem heatSum_mono_domain {g : Geometry} {j : ℕ}
    {D E : Set (Jet g j)} (hDE : D ⊆ E) (q : Jet g j → ℝ)
    {T : ℝ} (hT : 0 < T) :
    (∑' k, heatWeight T (minmaxOn D q k)) ≤
      ∑' k, heatWeight T (minmaxOn E q k) := by
  apply ENNReal.tsum_le_tsum
  intro k
  rw [heatWeight_eq_operators, heatWeight_eq_operators]
  apply SFLean.Full.W.OPW038.heatWeight_antitone T⁻¹ (inv_nonneg.mpr hT.le)
  exact SFLean.Full.W.OPW037.minmax_mono_domain Prod.fst D E q hDE k

/-- The bounded attractive field costs at most the scalar exponential factor. -/
theorem field_heat_le {g : Geometry} {j : ℕ} (D : Set (Jet g j))
    {W : Point → ℝ} (hW : boundedField W) {M : ℝ} (hM : ∀ x, W x ≤ M)
    {T : ℝ} (hT : 0 < T) :
    (∑' k, heatWeight T (minmaxOn D (fieldEnergy W) k)) ≤
      ENNReal.ofReal (Real.exp ((j : ℝ)*M/T)) *
        ∑' k, heatWeight T (minmaxOn D kinetic k) := by
  rw [heatSum_eq_operators, heatSum_eq_operators]
  have hbound : ∀ u ∈ D,
      1 * kinetic u + (-((j : ℝ)*M)) * ‖u.1‖^2 ≤ fieldEnergy W u := by
    intro u _
    have hp := SFLean.Full.W.THX001.potential_le hW hM u
    dsimp only [fieldEnergy]
    linarith
  have h := SFLean.Full.W.OPW038.heatSum_affine_le Prod.fst D
    kinetic (fieldEnergy W) 1 (-((j : ℝ)*M)) zero_lt_one hbound
    T⁻¹ (inv_nonneg.mpr hT.le)
  have hexp : -T⁻¹ * -((j : ℝ)*M) = (j : ℝ)*M/T := by ring
  simpa only [mul_one, hexp] using h

/-- Removing symmetry and all pair constraints preserves the container walls. -/
theorem container_formDomain_subset_free (U : Set Point) (r : ℝ) (j : ℕ) :
    formDomain (.container U) r j univ true ⊆
      formDomain (.container U) (-1) j univ false := by
  apply closure_mono
  rintro u ⟨f, hf, hp, hc, hs, _, hfl, hfd, hu⟩
  refine ⟨f, hf, hp, hc, ?_, by simp, hfl, hfd, hu⟩
  intro X hX
  refine ⟨(hs hX).1, ?_⟩
  intro i k _
  change (-1 : ℝ) < Real.sqrt _
  linarith [Real.sqrt_nonneg (∑ c : Fin 3, (X i c - X k c)^2)]

theorem container_partition_le_free (p : Parameters) (U : Set Point)
    (hg : p.geometry = .container U) (hT : 0 < p.T) (j : ℕ) (hj : 0 < j)
    {W : Point → ℝ} (hW : boundedField W) {M : ℝ} (hM : ∀ x, W x ≤ M) :
    partition p j W ≤ ENNReal.ofReal (Real.exp ((j : ℝ)*M/p.T)) *
      freeContainerHeat U j p.T := by
  rw [partition, ite_eq_right (Nat.ne_of_gt hj)]
  have h := field_heat_le (formDomain p.geometry (radius p) j univ true) hW hM hT
  refine h.trans (mul_le_mul_right ?_ _)
  rw [hg]
  exact heatSum_mono_domain (container_formDomain_subset_free U (radius p) j) kinetic hT

theorem heatComparison_mono (p : Parameters) (hT : 0 < p.T)
    {C D : ℝ} (hC : 0 ≤ C) (hCD : C ≤ D) (h : HeatComparisonStatement p C) :
    HeatComparisonStatement p D := by
  have hsize : 0 ≤ size p.geometry := by
    cases p.geometry with
    | torus L => exact (pow_pos L.property 3).le
    | container U => exact ENNReal.toReal_nonneg
  have hzero : 0 ≤ zeroMode p.geometry := by
    cases p.geometry with
    | torus L => exact inv_nonneg.mpr (pow_pos L.property 3).le
    | container U => exact le_rfl
  have hs : 0 ≤ zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ) :=
    add_nonneg hzero (Real.rpow_nonneg hT.le _)
  have hb : C * size p.geometry * (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)) ≤
      D * size p.geometry * (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD hsize) hs
  intro j W M hW hM hMpos
  refine (h j W M hW hM hMpos).trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg hC hsize) hs) hb j

/-- The container conclusion uses only the free one-particle volume estimate
and the free labelled product estimate. -/
theorem container_heat_comparison
    (C : ℝ) (hC : 0 < C)
    (hOne : ∀ U : Set Point, geometryValid (.container U) → ∀ T : ℝ, 0 < T →
      freeContainerHeat U 1 T ≤
        ENNReal.ofReal (C * (euclideanLaw U).toReal * Real.rpow T (3/2 : ℝ)))
    (hTensor : ContainerTensorHeatStatement)
    (p : Parameters) (U : Set Point) (hg : p.geometry = .container U)
    (hU : geometryValid (.container U)) (hT : 0 < p.T) :
    HeatComparisonStatement p C := by
  intro j W M hW hM _
  by_cases hj : j = 0
  · subst j
    simp [partition]
  have hjpos : 0 < j := Nat.pos_of_ne_zero hj
  have hbase : C * size p.geometry *
      (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)) =
      C * (euclideanLaw U).toReal * Real.rpow p.T (3/2 : ℝ) := by
    rw [hg]
    simp only [size, zeroMode, zero_add]
  have hbase_nonneg : 0 ≤ C * size p.geometry *
      (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)) := by
    rw [hbase]
    exact mul_nonneg (mul_nonneg hC.le ENNReal.toReal_nonneg)
      (Real.rpow_nonneg hT.le _)
  have hfree : freeContainerHeat U j p.T ≤
      ENNReal.ofReal (C * size p.geometry *
        (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)))^j := by
    rw [hbase]
    exact (hTensor U hU j hjpos p.T hT).trans
      (pow_le_pow_left' (hOne U hU p.T hT) j)
  calc
    partition p j W ≤ ENNReal.ofReal (Real.exp ((j : ℝ)*M/p.T)) *
        freeContainerHeat U j p.T :=
      container_partition_le_free p U hg hT j hjpos hW hM
    _ ≤ ENNReal.ofReal (Real.exp ((j : ℝ)*M/p.T)) *
        ENNReal.ofReal (C * size p.geometry *
          (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)))^j :=
      mul_le_mul_right hfree _
    _ = ENNReal.ofReal (Real.exp ((j : ℝ)*M/p.T) *
        (C * size p.geometry *
          (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)))^j) := by
      rw [← ENNReal.ofReal_pow hbase_nonneg,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem HeatComparisonStatement_of_residuals
    (hOne : ContainerOneParticleHeatStatement) (hTensor : ContainerTensorHeatStatement) :
    SFLean.Full.Contrib.AFD.HeatComparisonStatement := by
  obtain ⟨C, hC, hOne⟩ := hOne
  refine ⟨max 4 C, lt_of_lt_of_le (by norm_num) (le_max_left 4 C), ?_⟩
  intro p hp hT
  cases hg : p.geometry with
  | torus L =>
    exact heatComparison_mono p hT (by norm_num) (le_max_left 4 C)
      (SFLean.Full.W.ARM04.torus_heat_comparison p L hg hT)
  | container U =>
    exact heatComparison_mono p hT hC.le (le_max_right 4 C)
      (container_heat_comparison C hC hOne hTensor p U hg (hg ▸ hp) hT)

end SFLean.Full.W.DEDUP02
