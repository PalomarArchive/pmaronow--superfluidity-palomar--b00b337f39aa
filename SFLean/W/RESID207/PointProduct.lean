module

public import SFLean.W.RESID207.SmoothCutoff
public import SFLean.W.RESID207.Restriction

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ContDiff BigOperators

namespace SFLean.Full.W.RESID207
open Thermal.Energy Thermal.Spatial

def pointProduct (n : ℕ) (m : Point → ℝ) (X : Config n) : ℂ :=
  (∏ i, m (X i) : ℝ)

theorem pointProduct_smooth (n : ℕ) {m : Point → ℝ} (hm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (pointProduct n m) := by
  exact Complex.ofRealCLM.contDiff.comp
    (contDiff_prod (t := Finset.univ) (f := fun i : Fin n => fun X : Config n => m (X i))
      (fun i _ => hm.comp (contDiff_apply ℝ Point i)))

theorem pointProduct_periodic (g : Geometry) (n : ℕ) {m : Point → ℝ}
    (hm : pointPeriodic g m) : periodic g n (pointProduct n m) := by
  cases g with
  | container U => trivial
  | torus L =>
    intro z X
    apply congrArg Complex.ofReal
    exact Finset.prod_congr rfl fun i _ => hm (z i) (X i)

theorem pointProduct_real_bound (n : ℕ) {m : Point → ℝ}
    (hm : ∀ x, m x ∈ Icc 0 1) (X : Config n) : |∏ i, m (X i)| ≤ 1 := by
  rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (hm (X i)).1)]
  exact Finset.prod_le_one₀ (fun i _ => (hm (X i)).1) (fun i _ => (hm (X i)).2)

theorem pointProduct_memLp (g : Geometry) (n : ℕ) {m : Point → ℝ}
    (hms : ContDiff ℝ ∞ m) (hm : ∀ x, m x ∈ Icc 0 1) :
    MemLp (pointProduct n m) ∞ (configLaw g n) := by
  apply memLp_top_of_bound (pointProduct_smooth n hms).continuous.aestronglyMeasurable 1
  exact Eventually.of_forall fun X => by
    simpa only [pointProduct, Complex.norm_real, Real.norm_eq_abs] using pointProduct_real_bound n hm X

theorem pointProduct_lipschitz (n : ℕ) {m : Point → ℝ} {K : ℝ≥0}
    (hmL : LipschitzWith K m) (hm : ∀ x, m x ∈ Icc 0 1) :
    LipschitzWith (∑ _i : Fin n, K) (fun X : Config n => ∏ i, m (X i)) := by
  apply ACAL25.lipschitz_prod_unit Finset.univ _ (fun _ => K) ?_ ?_
  · intro i _
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    exact (hmL.dist_le_mul (X i) (Y i)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist X Y i) K.coe_nonneg)
  · exact fun i _ X => hm (X i)

theorem pointProduct_derivative_memLp (g : Geometry) (n : ℕ) {m : Point → ℝ}
    {K : ℝ≥0} (hms : ContDiff ℝ ∞ m) (hmL : LipschitzWith K m)
    (hm : ∀ x, m x ∈ Icc 0 1) (p : Direction n) :
    MemLp (derivative n (pointProduct n m) p) ∞ (configLaw g n) := by
  have hL : LipschitzWith (∑ _i : Fin n, K) (pointProduct n m) := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    change dist (Complex.ofReal (∏ i, m (X i))) (Complex.ofReal (∏ i, m (Y i))) ≤ _
    rw [Complex.isometry_ofReal.dist_eq]
    exact (pointProduct_lipschitz n hmL hm).dist_le_mul X Y
  have hcont : Continuous (derivative n (pointProduct n m) p) :=
    ((pointProduct_smooth n hms).continuous_fderiv (by simp)).clm_apply continuous_const
  apply memLp_top_of_bound hcont.aestronglyMeasurable (∑ _i : Fin n, (K : ℝ))
  exact Eventually.of_forall fun X => by
    calc
      ‖derivative n (pointProduct n m) p X‖ ≤
          ‖fderiv ℝ (pointProduct n m) X‖ * ‖(Pi.single p.1 (Pi.single p.2 (1 : ℝ)) : Config n)‖ :=
        (fderiv ℝ (pointProduct n m) X).le_opNorm _
      _ ≤ ∑ _i : Fin n, (K : ℝ) := by
        simpa only [Pi.norm_single, norm_one, mul_one, NNReal.coe_sum] using
          norm_fderiv_le_of_lipschitz ℝ hL (x₀ := X)

theorem pointProduct_support (n : ℕ) (m : Point → ℝ) :
    tsupport (pointProduct n m) ⊆ {X : Config n | ∀ i, X i ∈ tsupport m} := by
  apply closure_minimal
  · intro X hx i
    apply subset_tsupport m
    have hp : (∏ i, m (X i)) ≠ 0 := by
      intro he
      exact hx (by simp [pointProduct, he])
    exact (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)
  · have he : {X : Config n | ∀ i, X i ∈ tsupport m} =
        ⋂ i : Fin n, (fun X : Config n => X i) ⁻¹' tsupport m := by ext X; simp
    rw [he]
    exact isClosed_iInter fun i => (isClosed_tsupport m).preimage (continuous_apply i)

theorem derivative_zero_of_eq_one {n : ℕ} {M : Config n → ℂ} {T : Set (Config n)}
    (hT : IsOpen T) (hM : ∀ X ∈ T, M X = 1) {X : Config n} (hX : X ∈ T)
    (p : Direction n) : derivative n M p X = 0 := by
  have he : M =ᶠ[𝓝 X] (fun _ => (1 : ℂ)) :=
    Filter.mem_of_superset (hT.mem_nhds hX) (fun Y hy => hM Y hy)
  simp only [derivative, he.fderiv_eq, fderiv_const_apply, _root_.zero_apply]

end SFLean.Full.W.RESID207
