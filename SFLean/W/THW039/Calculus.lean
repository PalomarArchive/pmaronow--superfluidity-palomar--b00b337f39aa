module

public import SFLean.W.THW039.Algebra

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW039

open SFLean.Full.Thermal.Energy

def permutationCLM {j : ℕ} (π : Equiv.Perm (Fin j)) : Config j →L[ℝ] Config j :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (π i))

theorem permutationCLM_apply {j : ℕ} (π : Equiv.Perm (Fin j)) (X : Config j) :
    permutationCLM π X = permuteConfig π X := rfl

theorem permutationVector_smooth {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (permutationVector f) := by
  apply (contDiff_piLp 2).mpr
  intro π
  exact hf.comp (permutationCLM π).contDiff

theorem regularizedRms_smooth {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (regularizedRms f ε) :=
  ((OAI.HilbertRegularization.smooth hε).comp (permutationVector_smooth hf)).const_smul _

theorem permutationVector_derivative {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (X : Config j)
    (p : Direction j) (π : Equiv.Perm (Fin j)) :
    (fderiv ℝ (permutationVector f) X (Pi.single p.1 (Pi.single p.2 1))) π =
      derivative j f (π.symm p.1, p.2) (permuteConfig π X) := by
  have hF := (permutationVector_smooth hf).differentiable (by simp) X
  have hi := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (permutationVector f X) π).comp X
    hF.hasFDerivAt).fderiv
  change fderiv ℝ (fun Y : Config j => (permutationVector f Y) π) X = _ at hi
  have he : (fun Y : Config j => (permutationVector f Y) π) = f ∘ permutationCLM π := rfl
  rw [he, fderiv_comp _ (hf.differentiable (by simp)).differentiableAt
    (permutationCLM π).differentiableAt, (permutationCLM π).fderiv] at hi
  have hp : permutationCLM π (Pi.single p.1 (Pi.single p.2 1)) =
      Pi.single (π.symm p.1) (Pi.single p.2 1) := by
    ext i c
    simp [permutationCLM, Pi.single_apply, Equiv.apply_eq_iff_eq_symm_apply]
  have hh := congrArg (fun d => d (Pi.single p.1 (Pi.single p.2 1))) hi
  simpa [ContinuousLinearMap.comp_apply, hp, derivative,
    permutationCLM_apply, PiLp.proj, PiLp.projₗ] using hh.symm

theorem regularizedRms_derivative_le {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) {ε : ℝ} (hε : 0 < ε)
    (X : Config j) (p : Direction j) :
    ‖derivative j (regularizedRms f ε) p X‖ ^ 2 ≤ (Nat.factorial j : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin j),
        ‖derivative j f (π.symm p.1, p.2) (permuteConfig π X)‖ ^ 2 := by
  have hF := (permutationVector_smooth hf).differentiable (by simp) X
  have hd := ((OAI.HilbertRegularization.hasFDerivAt hε (permutationVector f X)).comp X
    hF.hasFDerivAt).const_smul (rmsScale j)
  have he : derivative j (regularizedRms f ε) p X = rmsScale j •
      OAI.HilbertRegularization.differential ε (permutationVector f X)
        (fderiv ℝ (permutationVector f) X (Pi.single p.1 (Pi.single p.2 1))) := by
    exact congrArg (fun d => d (Pi.single p.1 (Pi.single p.2 1))) hd.fderiv
  rw [he, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, rmsScale_sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb := pow_le_pow_left₀ (norm_nonneg _)
    (OAI.HilbertRegularization.differential_apply_le ε (permutationVector f X)
      (fderiv ℝ (permutationVector f) X (Pi.single p.1 (Pi.single p.2 1)))) 2
  simpa only [EuclideanSpace.norm_sq_eq, permutationVector_derivative hf] using hb

theorem regularizedRms_periodic {g : Geometry} {j : ℕ} {f : Config j → ℂ}
    (hf : periodic g j f) (ε : ℝ) : periodic g j (regularizedRms f ε) := by
  cases g with
  | container U => trivial
  | torus L =>
    intro z X
    have he : permutationVector f (fun i c => X i c + L.val * (z i c : ℝ)) =
        permutationVector f X := by
      ext π
      exact hf (fun i c => z (π i) c) (permuteConfig π X)
    unfold regularizedRms
    rw [he]

theorem allowed_permute {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    (π : Equiv.Perm (Fin j)) {X : Config j} (hX : X ∈ allowed g r j O) :
    permuteConfig π X ∈ allowed g r j O := by
  refine ⟨fun i => hX.1 (π i), fun i k hik => ?_⟩
  exact hX.2 (π i) (π k) (fun h => hik (π.injective h))

theorem regularizedRms_support {g : Geometry} {r : ℝ} {j : ℕ} {O : Set Point}
    {f : Config j → ℂ} (hf : tsupport f ⊆ allowed g r j O) {ε : ℝ} (hε : 0 < ε) :
    tsupport (regularizedRms f ε) ⊆ allowed g r j O := by
  have hs : tsupport (regularizedRms f ε) ⊆
      ⋃ π : Equiv.Perm (Fin j), (permuteConfig π) ⁻¹' tsupport f := by
    apply closure_minimal _ (isClosed_iUnion_of_finite fun π =>
      isClosed_tsupport f |>.preimage (permutationHomeomorph π).continuous)
    intro X hX
    by_contra hn
    have hz : permutationVector f X = 0 := by
      ext π
      change f (permuteConfig π X) = 0
      exact image_eq_zero_of_notMem_tsupport (fun h => hn (mem_iUnion.mpr ⟨π, h⟩))
    apply hX
    simp only [regularizedRms, hz, OAI.HilbertRegularization.zero hε.le, smul_zero]
  intro X hX
  obtain ⟨π, hπ⟩ := mem_iUnion.mp (hs hX)
  have hh := allowed_permute π.symm (hf hπ)
  have he : permuteConfig π.symm (permuteConfig π X) = X :=
    (permutationHomeomorph π).left_inv X
  rwa [he] at hh

theorem regularizedRms_compact {j : ℕ} {f : Config j → ℂ}
    (hf : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (regularizedRms f ε) := by
  have hv : HasCompactSupport (permutationVector f) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion (fun π : Equiv.Perm (Fin j) =>
        hf.comp_homeomorph (permutationHomeomorph π) |>.isCompact))
    intro X hX
    by_contra hn
    apply hX
    ext π
    change f (permuteConfig π X) = 0
    have hnπ : X ∉ tsupport (f ∘ permutationHomeomorph π) :=
      fun h => hn (mem_iUnion.mpr ⟨π, h⟩)
    rw [tsupport_comp_eq_preimage f (permutationHomeomorph π)] at hnπ
    exact image_eq_zero_of_notMem_tsupport hnπ
  change HasCompactSupport ((fun _ : Config j => rmsScale j) •
    (OAI.HilbertRegularization.regularize ε ∘ permutationVector f))
  exact (hv.comp_left (OAI.HilbertRegularization.zero hε.le)).smul_left

def gradientVector {j : ℕ} (f : Config j → ℂ) (p : Direction j) (X : Config j) :
    EuclideanSpace ℂ (Equiv.Perm (Fin j)) :=
  WithLp.toLp 2 (fun π => derivative j f (π.symm p.1, p.2) (permuteConfig π X))

theorem gradientVector_memLp (g : Geometry) {j : ℕ} {f : Config j → ℂ}
    (hf : ∀ p, MemLp (derivative j f p) 2 (configLaw g j)) (p : Direction j) :
    MemLp (gradientVector f p) 2 (configLaw g j) := by
  apply memLp_piLp_iff.mpr
  intro π
  exact (hf (π.symm p.1, p.2)).comp_measurePreserving (measurePreserving_permuteConfig g π)

theorem regularizedRms_derivative_norm_le {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) {ε : ℝ} (hε : 0 < ε)
    (X : Config j) (p : Direction j) :
    ‖derivative j (regularizedRms f ε) p X‖ ≤ rmsScale j * ‖gradientVector f p X‖ := by
  have hh := regularizedRms_derivative_le hf hε X p
  rw [← rmsScale_sq, ← show ‖gradientVector f p X‖ ^ 2 =
    ∑ π : Equiv.Perm (Fin j),
      ‖derivative j f (π.symm p.1, p.2) (permuteConfig π X)‖ ^ 2 from
      EuclideanSpace.norm_sq_eq _] at hh
  nlinarith [norm_nonneg (derivative j (regularizedRms f ε) p X),
    mul_nonneg (rmsScale_pos j).le (norm_nonneg (gradientVector f p X))]

theorem regularizedRms_derivative_memLp (g : Geometry) {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hd : ∀ p, MemLp (derivative j f p) 2 (configLaw g j))
    {ε : ℝ} (hε : 0 < ε) (p : Direction j) :
    MemLp (derivative j (regularizedRms f ε) p) 2 (configLaw g j) := by
  have hc : Continuous (derivative j (regularizedRms f ε) p) :=
    ((regularizedRms_smooth hf hε).continuous_fderiv (by simp)).clm_apply continuous_const
  apply ((gradientVector_memLp g hd p).norm.const_mul (rmsScale j)).of_le
    hc.aestronglyMeasurable
  exact Eventually.of_forall fun X => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (rmsScale_pos j).le (norm_nonneg _))] using
      regularizedRms_derivative_norm_le hf hε X p

theorem regularizedRms_energy_le (g : Geometry) {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hd : ∀ p, MemLp (derivative j f p) 2 (configLaw g j)) {ε : ℝ} (hε : 0 < ε) :
    (∑ p : Direction j,
      ‖(regularizedRms_derivative_memLp g hf hd hε p).toLp
        (derivative j (regularizedRms f ε) p)‖ ^ 2) ≤
      ∑ p : Direction j, ‖(hd p).toLp (derivative j f p)‖ ^ 2 := by
  have hi (π : Equiv.Perm (Fin j)) (p : Direction j) :
      (∫ X, ‖derivative j f (π.symm p.1, p.2) (permuteConfig π X)‖ ^ 2 ∂configLaw g j) =
        ∫ X, ‖derivative j f (π.symm p.1, p.2) X‖ ^ 2 ∂configLaw g j :=
    (measurePreserving_permuteConfig g π).integral_comp
      (permutationHomeomorph π).toMeasurableEquiv.measurableEmbedding
      (fun X => ‖derivative j f (π.symm p.1, p.2) X‖ ^ 2)
  have hp (p : Direction j) :
      ‖(regularizedRms_derivative_memLp g hf hd hε p).toLp
        (derivative j (regularizedRms f ε) p)‖ ^ 2 ≤
      (Nat.factorial j : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin j),
        ‖(hd (π.symm p.1, p.2)).toLp (derivative j f (π.symm p.1, p.2))‖ ^ 2 := by
    simp_rw [OAI.HardSphere.norm_sq_toLp_eq_integral]
    simp_rw [← hi]
    rw [← integral_finsetSum (f := fun π X =>
      ‖derivative j f (π.symm p.1, p.2) (permuteConfig π X)‖ ^ 2) Finset.univ
        (fun π _ => ((hd _).comp_measurePreserving
          (measurePreserving_permuteConfig g π)).integrable_norm_pow (by norm_num)),
      ← integral_const_mul]
    apply integral_mono
    · exact (regularizedRms_derivative_memLp g hf hd hε p).integrable_norm_pow (by norm_num)
    · simpa only [EuclideanSpace.norm_sq_eq, gradientVector] using
        ((gradientVector_memLp g hd p).integrable_norm_pow (by norm_num)).const_mul
          (Nat.factorial j : ℝ)⁻¹
    · exact fun X => regularizedRms_derivative_le hf hε X p
  apply (Finset.sum_le_sum fun p _ => hp p).trans_eq
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hs (π : Equiv.Perm (Fin j)) :
      (∑ p : Direction j, ‖(hd (π.symm p.1, p.2)).toLp
        (derivative j f (π.symm p.1, p.2))‖ ^ 2) =
      ∑ p : Direction j, ‖(hd p).toLp (derivative j f p)‖ ^ 2 :=
    Equiv.sum_comp (π.symm.prodCongr (Equiv.refl (Fin 3)))
      (fun p => ‖(hd p).toLp (derivative j f p)‖ ^ 2)
  simp_rw [hs]
  have hfac : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  simp [Fintype.card_perm, Fintype.card_fin, hfac]

end SFLean.Full.W.THW039
