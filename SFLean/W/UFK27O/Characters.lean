module

public import SFLean.W.UFK29.PeriodicCoreClosabilityProof
public import SFLean.W.UFK07S.PeriodicGeometry
public import SFLean.W.UFK10S.FreePeriodic

@[expose] public section

/-! Normalized periodic characters: a Hilbert basis of the periodic L² space and
their smooth jets. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff ComplexConjugate

namespace SFLean.Full.W.UFK27O

open Operators Contrib.BHYP

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)

/-- Total mass of the cell law. -/
def cellVolume : ℝ := L.val ^ Fintype.card ι

omit [DecidableEq ι] in
theorem cellVolume_pos : 0 < cellVolume ι L := pow_pos L.property _

/-- Normalizing constant of the characters. -/
def charNorm : ℝ := (Real.sqrt (cellVolume ι L))⁻¹

def normChar (k : ι → ℤ) (x : Periodic ι L) : ℂ :=
  (charNorm ι L : ℂ) * UFK29.character ι L k x

theorem normChar_lift_contDiff (k : ι → ℤ) :
    ContDiff ℝ ∞ (fun z : ι → ℝ => normChar ι L k (periodicProject ι L z)) :=
  contDiff_const.mul (UFK29.character_lift_contDiff ι L k)

theorem normChar_continuous (k : ι → ℤ) : Continuous (normChar ι L k) :=
  UFK07S.continuous_of_lift (normChar_lift_contDiff ι L k).continuous

theorem normChar_memLp (k : ι → ℤ) : MemLp (normChar ι L k) 2 (periodicLaw ι L) := by
  letI := HFKA06.periodicLaw_finite ι L
  letI : Fact (0 < L.val) := ⟨L.property⟩
  exact (normChar_continuous ι L k).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def charVec (k : ι → ℤ) : PeriodicL2 ι L := (normChar_memLp ι L k).toLp _

omit [DecidableEq ι] in
theorem circle_integral_fourier (n : ℤ) :
    (∫ y, fourier n y ∂circleLaw L) = if n = 0 then (L.val : ℂ) else 0 := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  split_ifs with hn
  · subst hn
    simp only [fourier_zero, integral_const, UFK29.circleLaw_real_univ L, Complex.real_smul,
      mul_one]
  · rw [UFK29.circleLaw_eq_volume L]
    exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hn L.property)

omit [DecidableEq ι] in
theorem integral_star_character_mul (k m : ι → ℤ) :
    (∫ x, star (UFK29.character ι L k x) * UFK29.character ι L m x ∂periodicLaw ι L) =
      if k = m then (cellVolume ι L : ℂ) else 0 := by
  have hpt (x : Periodic ι L) : star (UFK29.character ι L k x) * UFK29.character ι L m x =
      ∏ i, fourier (m i - k i) (x i) := by
    simp only [UFK29.character, star_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [sub_eq_add_neg, fourier_add, fourier_neg, mul_comm]
    rfl
  letI : IsFiniteMeasure (circleLaw L) := UFK10S.circleLaw_finite L
  simp_rw [hpt]
  unfold periodicLaw
  rw [integral_fintype_prod_eq_prod (fun i y => fourier (m i - k i) y)]
  simp_rw [circle_integral_fourier L, sub_eq_zero]
  split_ifs with h
  · subst h
    simp [cellVolume, Finset.prod_const, Finset.card_univ]
  · obtain ⟨i, hi⟩ : ∃ i, k i ≠ m i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi])

theorem inner_charVec (k : ι → ℤ) (g : PeriodicL2 ι L) :
    inner ℂ (charVec ι L k) g = ∫ x, star (normChar ι L k x) * g x ∂periodicLaw ι L := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(normChar_memLp ι L k).coeFn_toLp] with x hx
  change inner ℂ (((normChar_memLp ι L k).toLp _ : PeriodicL2 ι L) x) (g x) = _
  rw [hx, RCLike.inner_apply, starRingEnd_apply, mul_comm]

theorem charVec_orthonormal : Orthonormal ℂ (charVec ι L) := by
  rw [orthonormal_iff_ite]
  intro k m
  rw [inner_charVec]
  have he : (∫ x, star (normChar ι L k x) * (charVec ι L m) x ∂periodicLaw ι L) =
      ∫ x, ((charNorm ι L)^2 : ℂ) *
        (star (UFK29.character ι L k x) * UFK29.character ι L m x) ∂periodicLaw ι L := by
    apply integral_congr_ae
    filter_upwards [(normChar_memLp ι L m).coeFn_toLp] with x hx
    change star (normChar ι L k x) * ((normChar_memLp ι L m).toLp _ : PeriodicL2 ι L) x = _
    rw [hx]
    simp only [normChar, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  rw [he, integral_const_mul, integral_star_character_mul]
  have hn : ((charNorm ι L)^2 : ℝ) * cellVolume ι L = 1 := by
    have hv := cellVolume_pos ι L
    unfold charNorm
    rw [inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
  split_ifs
  · rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, hn, Complex.ofReal_one]
  · rw [mul_zero]

theorem characterLp_eq (k : ι → ℤ) :
    UFK29.characterLp ι L k = ((charNorm ι L)⁻¹ : ℂ) • charVec ι L k := by
  letI := HFKA06.periodicLaw_finite ι L
  letI : Fact (0 < L.val) := ⟨L.property⟩
  apply Lp.ext
  have h1 : (UFK29.characterLp ι L k : Periodic ι L → ℂ) =ᵐ[periodicLaw ι L]
      UFK29.character ι L k := by
    unfold UFK29.characterLp
    exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicLaw ι L)
      (UFK29.characterMap ι L k)
  filter_upwards [h1, Lp.coeFn_smul ((charNorm ι L)⁻¹ : ℂ) (charVec ι L k),
    (normChar_memLp ι L k).coeFn_toLp] with x hx hs hc
  rw [hx, hs, Pi.smul_apply]
  change _ = _ • ((normChar_memLp ι L k).toLp _ : PeriodicL2 ι L) x
  rw [hc]
  have hne : (charNorm ι L : ℂ) ≠ 0 := by
    unfold charNorm
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero
      (Real.sqrt_pos.mpr (cellVolume_pos ι L)).ne')
  simp only [normChar, smul_eq_mul]
  field_simp

theorem charVec_span_dense :
    ⊤ ≤ (Submodule.span ℂ (Set.range (charVec ι L))).topologicalClosure := by
  rw [← UFK29.characterLp_span_dense ι L]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  rw [characterLp_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The normalized character Hilbert basis of the periodic L² space. -/
def charBasis : HilbertBasis (ι → ℤ) ℂ (PeriodicL2 ι L) :=
  HilbertBasis.mk (charVec_orthonormal ι L) (charVec_span_dense ι L)

theorem charBasis_apply (k : ι → ℤ) : charBasis ι L k = charVec ι L k := by
  unfold charBasis
  rw [HilbertBasis.coe_mk]

theorem periodicDerivative_normChar (k : ι → ℤ) (i : ι) :
    periodicDerivative ι L (normChar ι L k) i =
      fun x => UFK29.frequencyFactor L (k i) * normChar ι L k x := by
  have hs : normChar ι L k = (charNorm ι L : ℂ) • UFK29.character ι L k := by
    funext x
    rfl
  rw [hs, HFKA06.periodicDerivative_smul ι L _ _ (UFK29.character_lift_contDiff ι L k)]
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, UFK29.periodicDerivative_character]
  ring

/-- The smooth jet of a normalized character. -/
def charJet (k : ι → ℤ) : FormJet (PeriodicL2 ι L) ι :=
  makeJet (charVec ι L k) (fun i => UFK29.frequencyFactor L (k i) • charVec ι L k)

theorem charJet_mem (k : ι → ℤ) :
    charJet ι L k ∈ periodicSmoothJets ι L univ := by
  have hd (i : ι) : MemLp (periodicDerivative ι L (normChar ι L k) i) 2 (periodicLaw ι L) := by
    rw [periodicDerivative_normChar]
    exact (normChar_memLp ι L k).const_mul _
  refine ⟨normChar ι L k, normChar_lift_contDiff ι L k,
    HasCompactSupport.of_compactSpace _, subset_univ _, normChar_memLp ι L k, hd, ?_⟩
  unfold charJet
  congr 1
  funext i
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (UFK29.frequencyFactor L (k i)) (charVec ι L k),
    (normChar_memLp ι L k).coeFn_toLp, (hd i).coeFn_toLp] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply]
  change _ • ((normChar_memLp ι L k).toLp _ : PeriodicL2 ι L) x = _
  rw [h2, periodicDerivative_normChar, smul_eq_mul]

theorem charJet_core (k : ι → ℤ) :
    charJet ι L k ∈ HFKA06.periodicCore ι L univ :=
  Submodule.le_topologicalClosure _ (charJet_mem ι L k)

end SFLean.Full.W.UFK27O
