module

public import SFLean.W.ACAL43.Coordinates
public import SFLean.W.ACAL06.MultiplierLaw
public import SFLean.W.ENW025.Trace

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators ENNReal Topology ComplexOrder

namespace SFLean.Full.W.RESID214
open SFLean.Full.Entropy SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.ACAL43

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def cellRestriction (E : Set α) (hE : MeasurableSet E) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  SFLean.Full.W.THW007.multiplier (E.indicator (fun _ => (1 : ℂ)))
    ((memLp_top_const (1 : ℂ)).indicator hE)

theorem cellRestriction_ae (E : Set α) (hE : MeasurableSet E) (u : Lp ℂ 2 μ) :
    cellRestriction E hE u =ᵐ[μ] E.indicator u := by
  filter_upwards [SFLean.Full.W.THW007.multiplier_ae
    (E.indicator (fun _ => (1 : ℂ))) ((memLp_top_const (1 : ℂ)).indicator hE) u]
    with x hx
  change cellRestriction E hE u x = _ at hx
  rw [hx]
  by_cases h : x ∈ E <;> simp [h]

theorem cellRestriction_inner (E : Set α) (hE : MeasurableSet E) (u v : Lp ℂ 2 μ) :
    inner ℂ (cellRestriction E hE u) (cellRestriction E hE v) =
      ∫ x in E, star (u x) * v x ∂μ := by
  rw [SFLean.Full.W.THW007.scalar_inner_integral, ← integral_indicator hE]
  apply integral_congr_ae
  filter_upwards [cellRestriction_ae E hE u, cellRestriction_ae E hE v] with x hu hv
  rw [hu, hv]
  by_cases hx : x ∈ E <;> simp [hx]

theorem cellRestriction_norm_sq (E : Set α) (hE : MeasurableSet E) (u : Lp ℂ 2 μ) :
    ‖cellRestriction E hE u‖ ^ 2 = ∫ x in E, ‖u x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), cellRestriction_inner E hE u u, ← integral_re]
  · apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change (star (u x) * u x).re = _
      simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · exact (SFLean.Full.W.THW007.scalar_pair_integrable u u).mono_measure
      Measure.restrict_le_self

theorem weight_le_one {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hs : HasSum w 1) (n : ℕ) :
    w n ≤ 1 := hs.tsum_eq ▸ hs.summable.le_tsum n (fun i _ => hw i)

theorem rootWeight_bounded {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hs : HasSum w 1) :
    ∃ C : ℝ, ∀ n, ‖(Real.sqrt (w n) : ℂ)‖ ≤ C := by
  refine ⟨1, fun n => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr (weight_le_one hw hs n)

def rootSynthesis {v : ℕ → Lp ℂ 2 μ} (hv : Orthonormal ℂ v)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hs : HasSum w 1) :
    Hilbert ℕ →L[ℂ] Lp ℂ 2 μ :=
  (synthesis hv).toContinuousLinearMap.comp
    (Vendor.QuantumTrace.diagonalMap (fun n => (Real.sqrt (w n) : ℂ))
      (rootWeight_bounded hw hs))

theorem rootSynthesis_basis {v : ℕ → Lp ℂ 2 μ} (hv : Orthonormal ℂ v)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hs : HasSum w 1) (n : ℕ) :
    rootSynthesis hv w hw hs (coordinateBasis ℕ n) = (Real.sqrt (w n) : ℂ) • v n := by
  rw [rootSynthesis, ContinuousLinearMap.comp_apply]
  have he : coordinateBasis ℕ n = lp.single 2 n (1 : ℂ) := by
    exact ((coordinateBasis ℕ).repr_symm_single n).symm
  rw [he, Vendor.QuantumTrace.diagonalMap_single, mul_one]
  have hes : lp.single 2 n (Real.sqrt (w n) : ℂ) =
      (Real.sqrt (w n) : ℂ) • coordinateBasis ℕ n := by
    rw [he]
    simpa only [smul_eq_mul, mul_one] using
      (lp.single_smul (E := fun _ : ℕ => ℂ) 2 n (Real.sqrt (w n) : ℂ) (1 : ℂ))
  rw [hes, map_smul]
  simp only [LinearIsometry.coe_toContinuousLinearMap, synthesis_basis]

def cellSandwich (C : Hilbert ℕ →L[ℂ] Lp ℂ 2 μ) (E : Set α)
    (hE : MeasurableSet E) : Operator ℕ :=
  let D := (cellRestriction E hE).comp C
  D.adjoint.comp D

theorem cellSandwich_positive (C : Hilbert ℕ →L[ℂ] Lp ℂ 2 μ)
    (E : Set α) (hE : MeasurableSet E) : (cellSandwich C E hE).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self _

theorem cellSandwich_pair (C : Hilbert ℕ →L[ℂ] Lp ℂ 2 μ)
    (E : Set α) (hE : MeasurableSet E) (x y : Hilbert ℕ) :
    inner ℂ x (cellSandwich C E hE y) =
      inner ℂ (cellRestriction E hE (C x)) (cellRestriction E hE (C y)) := by
  change inner ℂ x (((cellRestriction E hE).comp C).adjoint
    (((cellRestriction E hE).comp C) y)) = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem cellSandwich_basis {v : ℕ → Lp ℂ 2 μ} (hv : Orthonormal ℂ v)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hs : HasSum w 1)
    (E : Set α) (hE : MeasurableSet E) (m n : ℕ) :
    inner ℂ (coordinateBasis ℕ m)
      (cellSandwich (rootSynthesis hv w hw hs) E hE (coordinateBasis ℕ n)) =
      (Real.sqrt (w m) : ℂ) * (Real.sqrt (w n) : ℂ) *
        ∫ x in E, star (v m x) * v n x ∂μ := by
  rw [cellSandwich_pair, rootSynthesis_basis, rootSynthesis_basis,
    map_smul, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, cellRestriction_inner]
  ring

theorem cellSandwich_diagonal {v : ℕ → Lp ℂ 2 μ} (hv : Orthonormal ℂ v)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hs : HasSum w 1)
    (E : Set α) (hE : MeasurableSet E) (n : ℕ) :
    SFLean.Full.Entropy.diagonal (coordinateBasis ℕ) (cellSandwich (rootSynthesis hv w hw hs) E hE) n =
      w n * ‖cellRestriction E hE (v n)‖ ^ 2 := by
  rw [SFLean.Full.Entropy.diagonal, cellSandwich_pair, rootSynthesis_basis, map_smul]
  change RCLike.re (inner ℂ
    ((Real.sqrt (w n) : ℂ) • cellRestriction E hE (v n))
    ((Real.sqrt (w n) : ℂ) • cellRestriction E hE (v n))) = _
  rw [inner_self_eq_norm_sq]
  simp only [norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (hw n)]

end SFLean.Full.W.RESID214
