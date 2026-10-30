module

public import SFLean.Full.Normal.Vocabulary
public import SFLean.Full.Operators.Heat
public import SFLean.Full.Operators.Fix.Reuse.OPW007.TorusInjective
public import OAI.Analysis.HardSphere.Fourier.CharacterDerivativeFactor
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ComplexConjugate

namespace SFLean.Full.W.NIX014

open SFLean.Full.Operators SFLean.Full.Normal
open SFLean.Full.Operators.Fix.Reuse.OPW007

theorem character_norm_eq (N : ℕ) (L : Length) (k : Direction N → ℤ) :
    ‖OAI.HardSphere.characterL2 N L k‖ = ‖OAI.HardSphere.characterL2 N L 0‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [OAI.HardSphere.characterL2_ae N L k,
    OAI.HardSphere.characterL2_ae N L 0] with X hk h0
  rw [hk, h0, OAI.HardSphere.configurationCharacter_norm,
    OAI.HardSphere.configurationCharacter_norm]

theorem character_ne_zero (N : ℕ) (L : Length) (k : Direction N → ℤ) :
    OAI.HardSphere.characterL2 N L k ≠ 0 := by
  intro h
  have heq : OAI.HardSphere.configurationCharacter N L k = 0 := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ)
      (MeasureSpace.volume : Measure (Configuration N L))
    simpa only [map_zero, OAI.HardSphere.characterL2] using h
  have hval := congrArg (fun f : C(Configuration N L, ℂ) => f 0) heq
  have hn := OAI.HardSphere.configurationCharacter_norm N L k 0
  rw [hval] at hn
  simp at hn

theorem factor_injective (L : Length) :
    Function.Injective (OAI.HardSphere.characterDerivativeFactor L) := by
  intro i j hij
  have hc : (2 : ℂ) * Real.pi * Complex.I / L.val ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr L.property.ne')
  have h : (2 : ℂ) * Real.pi * Complex.I / L.val * (i : ℂ) =
      (2 : ℂ) * Real.pi * Complex.I / L.val * (j : ℂ) := by
    calc
      _ = OAI.HardSphere.characterDerivativeFactor L i := by
        unfold OAI.HardSphere.characterDerivativeFactor
        push_cast
        ring
      _ = OAI.HardSphere.characterDerivativeFactor L j := hij
      _ = _ := by
        unfold OAI.HardSphere.characterDerivativeFactor
        push_cast
        ring
  exact_mod_cast mul_left_cancel₀ hc h

theorem factor_neg_conj (L : Length) (i : ℤ) :
    -conj (OAI.HardSphere.characterDerivativeFactor L i) =
      OAI.HardSphere.characterDerivativeFactor L i := by
  simp only [OAI.HardSphere.characterDerivativeFactor, Nat.cast_ofNat,
    map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  ring

theorem character_orthogonal (N : ℕ) (L : Length) {k l : Direction N → ℤ}
    (hkl : k ≠ l) :
    inner ℂ (OAI.HardSphere.characterL2 N L k) (OAI.HardSphere.characterL2 N L l) = 0 := by
  classical
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hkl
  have hv : (OAI.HardSphere.characterTest N L (-1) (by norm_num) l).jet ∈
      OAI.HardSphere.dirichletDomain N L (-1) := subset_closure ⟨_, rfl⟩
  have h := OAI.HardSphere.character_weak_derivative hv k p
  rw [OAI.HardSphere.characterTest_jet, inner_smul_right, factor_neg_conj] at h
  have hne : OAI.HardSphere.characterDerivativeFactor L (l p) -
      OAI.HardSphere.characterDerivativeFactor L (k p) ≠ 0 :=
    sub_ne_zero.mpr (fun hh => hp (factor_injective L hh).symm)
  exact (mul_eq_zero.mp (show (OAI.HardSphere.characterDerivativeFactor L (l p) -
    OAI.HardSphere.characterDerivativeFactor L (k p)) *
      inner ℂ (OAI.HardSphere.characterL2 N L k) (OAI.HardSphere.characterL2 N L l) = 0 by
        linear_combination h)).resolve_left hne

def normalizedCharacter (N : ℕ) (L : Length) (k : Direction N → ℤ) :
    OAI.HardSphere.ScalarL2 N L :=
  ((‖OAI.HardSphere.characterL2 N L 0‖⁻¹ : ℝ) : ℂ) • OAI.HardSphere.characterL2 N L k

theorem normalizedCharacter_orthonormal (N : ℕ) (L : Length) :
    Orthonormal ℂ (normalizedCharacter N L) := by
  constructor
  · intro k
    simp only [normalizedCharacter, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), character_norm_eq]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (character_ne_zero N L 0))
  · intro k l hkl
    simp only [normalizedCharacter, inner_smul_left, inner_smul_right,
      character_orthogonal N L hkl, mul_zero]

theorem normalizedCharacter_dense (N : ℕ) (L : Length) :
    (Submodule.span ℂ (Set.range (normalizedCharacter N L))).topologicalClosure = ⊤ := by
  apply eq_top_iff.mpr
  rw [← OAI.HardSphere.characterL2_span_dense N L]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  have hn := norm_ne_zero_iff.mpr (character_ne_zero N L 0)
  have hm := (Submodule.span ℂ (Set.range (normalizedCharacter N L))).smul_mem
    (‖OAI.HardSphere.characterL2 N L 0‖ : ℂ) (Submodule.subset_span (mem_range_self k))
  convert! hm using 1
  simp only [normalizedCharacter, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hn, Complex.ofReal_one, one_smul]

def fourierBasis (N : ℕ) (L : Length) :
    HilbertBasis (Direction N → ℤ) ℂ (OAI.HardSphere.ScalarL2 N L) :=
  HilbertBasis.mk (normalizedCharacter_orthonormal N L) (normalizedCharacter_dense N L).ge

theorem fourierBasis_apply (N : ℕ) (L : Length) (k : Direction N → ℤ) :
    fourierBasis N L k = normalizedCharacter N L k := by
  exact congrFun (HilbertBasis.coe_mk _ _) k

theorem fourier_parseval (N : ℕ) (L : Length) (f : OAI.HardSphere.ScalarL2 N L) :
    HasSum (fun k => ‖inner ℂ (fourierBasis N L k) f‖ ^ 2) (‖f‖ ^ 2) := by
  have h := ((fourierBasis N L).hasSum_inner_mul_inner f f).mapL Complex.reCLM
  convert! h using 1
  · ext k
    simp only [Complex.reCLM_apply]
    conv_rhs => rw [← inner_conj_symm f (fourierBasis N L k), Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  · simp [← Complex.ofReal_pow]

theorem fourier_weak_derivative {N : ℕ} {L : Length} {a : ℝ}
    {u : OAI.HardSphere.Jet N L} (hu : u ∈ OAI.HardSphere.dirichletDomain N L a)
    (k : Direction N → ℤ) (p : Direction N) :
    inner ℂ (fourierBasis N L k) (u.2 p) =
      OAI.HardSphere.characterDerivativeFactor L (k p) * inner ℂ (fourierBasis N L k) u.1 := by
  simp only [fourierBasis_apply, normalizedCharacter, inner_smul_left,
    OAI.HardSphere.character_weak_derivative hu, factor_neg_conj]
  ring

theorem factor_norm_sq (L : Length) (i : ℤ) :
    ‖OAI.HardSphere.characterDerivativeFactor L i‖ ^ 2 = (2 * Real.pi * i / L.val) ^ 2 := by
  simp only [OAI.HardSphere.characterDerivativeFactor, Nat.cast_ofNat, norm_div, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    Complex.norm_intCast, div_pow, mul_pow, sq_abs]

theorem fourier_energy {N : ℕ} {L : Length} {a : ℝ}
    {u : OAI.HardSphere.Jet N L} (hu : u ∈ OAI.HardSphere.dirichletDomain N L a) :
    HasSum (fun k => freeTorusEnergy N L k * ‖inner ℂ (fourierBasis N L k) u.1‖ ^ 2)
      (∑ p : Direction N, ‖u.2 p‖ ^ 2) := by
  have hp (p : Direction N) :
      HasSum (fun k => (2 * Real.pi * k p / L.val) ^ 2 *
        ‖inner ℂ (fourierBasis N L k) u.1‖ ^ 2) (‖u.2 p‖ ^ 2) := by
    convert fourier_parseval N L (u.2 p) using 1
    ext k
    rw [fourier_weak_derivative hu, norm_mul, mul_pow, factor_norm_sq]
  have hsum := hasSum_sum (s := Finset.univ) (fun p _ => hp p)
  convert! hsum using 1
  funext k
  simp only [freeTorusEnergy, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem fourier_tail_lower {N : ℕ} {L : Length} {a : ℝ}
    {u : OAI.HardSphere.Jet N L} (hu : u ∈ OAI.HardSphere.dirichletDomain N L a)
    (e : ℕ ≃ (Direction N → ℤ)) (he : Monotone (fun j => freeTorusEnergy N L (e j)))
    (k : ℕ) (hz : ∀ j : Fin k, inner ℂ (fourierBasis N L (e j.val)) u.1 = 0) :
    freeTorusEnergy N L (e k) * ‖u.1‖ ^ 2 ≤ ∑ p : Direction N, ‖u.2 p‖ ^ 2 := by
  apply hasSum_le _ ((fourier_parseval N L u.1).mul_left (freeTorusEnergy N L (e k)))
    (fourier_energy hu)
  intro w
  by_cases hj : e.symm w < k
  · have hw := hz ⟨e.symm w, hj⟩
    simp only [e.apply_symm_apply] at hw
    simp only [hw, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [e.apply_symm_apply] using he (le_of_not_gt hj)

end SFLean.Full.W.NIX014
