module

public import SFLean.Full.Thermal.Energy.Insertion
public import OAI.Analysis.HardSphere.Operators.Regularize
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW039

open SFLean.Full.Thermal.Energy

def permuteConfig {j : ℕ} (π : Equiv.Perm (Fin j)) (X : Config j) : Config j :=
  fun i => X (π i)

def permutationHomeomorph {j : ℕ} (π : Equiv.Perm (Fin j)) : Config j ≃ₜ Config j where
  toFun := permuteConfig π
  invFun := permuteConfig π.symm
  left_inv X := by ext i c; simp [permuteConfig]
  right_inv X := by ext i c; simp [permuteConfig]
  continuous_toFun := continuous_pi (fun i => continuous_apply (π i))
  continuous_invFun := continuous_pi (fun i => continuous_apply (π.symm i))

def permutationVector {j : ℕ} (f : Config j → ℂ) (X : Config j) :
    EuclideanSpace ℂ (Equiv.Perm (Fin j)) :=
  WithLp.toLp 2 (fun π => f (permuteConfig π X))

def rmsScale (j : ℕ) : ℝ := (Real.sqrt (Nat.factorial j : ℝ))⁻¹

def rmsValue {j : ℕ} (f : Config j → ℂ) (X : Config j) : ℂ :=
  (rmsScale j * ‖permutationVector f X‖ : ℝ)

def regularizedRms {j : ℕ} (f : Config j → ℂ) (ε : ℝ) (X : Config j) : ℂ :=
  rmsScale j • OAI.HilbertRegularization.regularize ε (permutationVector f X)

theorem measurePreserving_permuteConfig (g : Geometry) {j : ℕ}
    (π : Equiv.Perm (Fin j)) :
    MeasurePreserving (permuteConfig π) (configLaw g j) (configLaw g j) := by
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin j => Point) π.symm :
      Config j → Config j) = permuteConfig π := by
    ext X i c
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft', permuteConfig]
  rw [← he]
  cases g with
  | torus L =>
    exact measurePreserving_piCongrLeft (fun _ : Fin j => Measure.pi
      (fun _ : Fin 3 => (stdOrthonormalBasis ℝ ℝ).toBasis.addHaar.restrict (Ico 0 L.val))) π.symm
  | container U =>
    exact measurePreserving_piCongrLeft (fun _ : Fin j => Measure.pi
      (fun _ : Fin 3 => (stdOrthonormalBasis ℝ ℝ).toBasis.addHaar)) π.symm

theorem rmsScale_pos (j : ℕ) : 0 < rmsScale j := by
  have hfac : 0 < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
  exact inv_pos.mpr (Real.sqrt_pos.mpr hfac)

theorem rmsScale_sq (j : ℕ) : rmsScale j ^ 2 = (Nat.factorial j : ℝ)⁻¹ := by
  have hfac : 0 ≤ (Nat.factorial j : ℝ) := Nat.cast_nonneg _
  simp only [rmsScale, inv_pow, Real.sq_sqrt hfac]

theorem rmsValue_sq {j : ℕ} (f : Config j → ℂ) (X : Config j) :
    ‖rmsValue f X‖ ^ 2 = (Nat.factorial j : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin j), ‖f (permuteConfig π X)‖ ^ 2 := by
  simp only [rmsValue, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    rmsScale_sq, EuclideanSpace.norm_sq_eq, permutationVector]

theorem permutationVector_norm_sq_permute {j : ℕ} (f : Config j → ℂ)
    (τ : Equiv.Perm (Fin j)) (X : Config j) :
    ‖permutationVector f (permuteConfig τ X)‖ ^ 2 = ‖permutationVector f X‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, permutationVector]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => ‖f (permuteConfig π X)‖ ^ 2)

theorem rmsValue_symmetric {j : ℕ} (f : Config j → ℂ) : symmetric j (rmsValue f) := by
  intro τ X
  have h := permutationVector_norm_sq_permute f τ X
  have hn : ‖permutationVector f (permuteConfig τ X)‖ = ‖permutationVector f X‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  change rmsValue f (permuteConfig τ X) = _
  unfold rmsValue
  rw [hn]

theorem regularizedRms_symmetric {j : ℕ} (f : Config j → ℂ) (ε : ℝ) :
    symmetric j (regularizedRms f ε) := by
  intro τ X
  change regularizedRms f ε (permuteConfig τ X) = _
  unfold regularizedRms
  unfold OAI.HilbertRegularization.regularize
  rw [permutationVector_norm_sq_permute]

theorem permutationVector_memLp (g : Geometry) {j : ℕ} {f : Config j → ℂ}
    (hf : MemLp f 2 (configLaw g j)) : MemLp (permutationVector f) 2 (configLaw g j) := by
  apply memLp_piLp_iff.mpr
  intro π
  exact hf.comp_measurePreserving (measurePreserving_permuteConfig g π)

theorem rmsValue_memLp (g : Geometry) {j : ℕ} {f : Config j → ℂ}
    (hf : MemLp f 2 (configLaw g j)) : MemLp (rmsValue f) 2 (configLaw g j) := by
  exact ((permutationVector_memLp g hf).norm.const_mul (rmsScale j)).ofReal

theorem regularizedRms_memLp (g : Geometry) {j : ℕ} {f : Config j → ℂ}
    (hf : MemLp f 2 (configLaw g j)) {ε : ℝ} (hε : 0 < ε) :
    MemLp (regularizedRms f ε) 2 (configLaw g j) := by
  exact ((OAI.HilbertRegularization.lipschitz hε).comp_memLp
    (OAI.HilbertRegularization.zero hε.le) (permutationVector_memLp g hf)).const_smul (rmsScale j)

theorem norm_rmsValue_toLp (g : Geometry) {j : ℕ} {f : Config j → ℂ}
    (hf : MemLp f 2 (configLaw g j)) :
    ‖(rmsValue_memLp g hf).toLp (rmsValue f)‖ = ‖hf.toLp f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [OAI.HardSphere.norm_sq_toLp_eq_integral, OAI.HardSphere.norm_sq_toLp_eq_integral]
  simp_rw [rmsValue_sq]
  rw [integral_const_mul, integral_finsetSum (f := fun π X => ‖f (permuteConfig π X)‖ ^ 2)
    Finset.univ (fun π _ => (hf.comp_measurePreserving
      (measurePreserving_permuteConfig g π)).integrable_norm_pow (by norm_num))]
  have hi (π : Equiv.Perm (Fin j)) :
      (∫ X, ‖f (permuteConfig π X)‖ ^ 2 ∂configLaw g j) =
        ∫ X, ‖f X‖ ^ 2 ∂configLaw g j :=
    (measurePreserving_permuteConfig g π).integral_comp
      (permutationHomeomorph π).toMeasurableEquiv.measurableEmbedding
      (fun X => ‖f X‖ ^ 2)
  simp_rw [hi]
  have hfac : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  simp [Fintype.card_perm, Fintype.card_fin, hfac]

def rmsScalar {g : Geometry} {j : ℕ} (u : Scalar g j) : Scalar g j :=
  (rmsValue_memLp g (Lp.memLp u)).toLp (rmsValue u)

theorem coe_rmsScalar {g : Geometry} {j : ℕ} (u : Scalar g j) :
    rmsScalar u =ᵐ[configLaw g j] rmsValue u := MemLp.coeFn_toLp _

theorem norm_rmsScalar {g : Geometry} {j : ℕ} (u : Scalar g j) :
    ‖rmsScalar u‖ = ‖u‖ := by
  simpa [rmsScalar] using norm_rmsValue_toLp g (Lp.memLp u)

theorem rmsScalar_sq {g : Geometry} {j : ℕ} (u : Scalar g j) :
    ∀ᵐ X ∂configLaw g j, ‖rmsScalar u X‖ ^ 2 = (Nat.factorial j : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin j), ‖u (permuteConfig π X)‖ ^ 2 := by
  filter_upwards [coe_rmsScalar u] with X hX
  rw [hX, rmsValue_sq]

theorem rmsScalar_symmetric {g : Geometry} {j : ℕ} (u : Scalar g j)
    (π : Equiv.Perm (Fin j)) :
    (fun X => rmsScalar u (permuteConfig π X)) =ᵐ[configLaw g j] rmsScalar u := by
  have hp := (measurePreserving_permuteConfig g π).quasiMeasurePreserving.ae_eq_comp
    (coe_rmsScalar u)
  filter_upwards [hp, coe_rmsScalar u] with X hX hY
  exact hX.trans ((rmsValue_symmetric u π X).trans hY.symm)

end SFLean.Full.W.THW039
