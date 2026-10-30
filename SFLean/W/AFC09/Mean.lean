module

public import SFLean.Full.Contrib.AFC.Tests

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AFC09
open SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC

theorem nonnegative_markov {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    {b : ℝ} (hb : 0 < b) :
    μ {x | b ≤ f x} ≤ ENNReal.ofReal ((∫ x, f x ∂μ) / b) := by
  have he : {x | b ≤ f x} = {x | ENNReal.ofReal b ≤ ENNReal.ofReal (f x)} := by
    ext x
    exact (ENNReal.ofReal_le_ofReal_iff (hn x)).symm
  rw [he]
  calc
    _ ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂μ) / ENNReal.ofReal b :=
      meas_ge_le_lintegral_div hi.aemeasurable.ennreal_ofReal
        (by positivity) ENNReal.ofReal_ne_top
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn),
        ENNReal.ofReal_div_of_pos hb]

theorem inverse_halfMesh_le (s : Spatial) (q : Parameters) (hs : spatialRanges s)
    (ha : alphaWindow s q) (hD : 0 < density q) (ht : 0 < q.t)
    (hq : scaleRanges s q) :
    (halfMesh q : ℝ)⁻¹ ≤ ((2*s.alpha0)^2/q.t)/(density q)^2 := by
  have hm : (0 : ℝ) < halfMesh q := by exact_mod_cast hq.2.1
  have halpha : 0 < q.alpha := lt_of_lt_of_le (by linarith [hs.1]) ha.1
  have hrad : radius q ^ 2 ≤ (2*s.alpha0)^2/(density q)^2 := by
    dsimp [radius]
    rw [div_pow]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ halpha.le ha.2 2) (sq_nonneg _)
  have htime : q.t * (density q)^2 ≤ (2*s.alpha0)^2*(halfMesh q : ℝ) :=
    (div_le_div_iff₀ hm (sq_pos_of_pos hD)).mp (hq.2.2.2.1.trans hrad)
  apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
  apply (le_div_iff₀ ht).mpr
  calc
    (halfMesh q : ℝ)⁻¹ * (density q)^2 * q.t =
        (q.t * (density q)^2)/(halfMesh q : ℝ) := by ring
    _ ≤ (2*s.alpha0)^2 := (div_le_iff₀ hm).mpr htime

theorem halfMesh_moment_le (s : Spatial) (q : Parameters) (hs : spatialRanges s)
    (ha : alphaWindow s q) (hD : 1 ≤ density q) (ht : 0 < q.t)
    (hq : scaleRanges s q) (k : ℕ) (a : ℝ) (hak : a ≤ 2*(k : ℝ)) :
    (halfMesh q : ℝ)^(-(k : ℝ)) ≤
      ((2*s.alpha0)^2/q.t)^k * density q^(-a) := by
  have hDpos : 0 < density q := lt_of_lt_of_le zero_lt_one hD
  have hm : (0 : ℝ) < halfMesh q := by exact_mod_cast hq.2.1
  have he : (((2*s.alpha0)^2/q.t)/(density q)^2)^k =
      ((2*s.alpha0)^2/q.t)^k * density q^(-(2*(k : ℝ))) := by
    rw [div_pow, Real.rpow_neg hDpos.le, Real.rpow_mul hDpos.le,
      Real.rpow_natCast, Real.rpow_two]
    rfl
  calc
    _ = ((halfMesh q : ℝ)⁻¹)^k := by
      rw [Real.rpow_neg hm.le, Real.rpow_natCast, inv_pow]
    _ ≤ (((2*s.alpha0)^2/q.t)/(density q)^2)^k :=
      pow_le_pow_left₀ (by positivity) (inverse_halfMesh_le s q hs ha hDpos ht hq) k
    _ = ((2*s.alpha0)^2/q.t)^k * density q^(-(2*(k : ℝ))) := he
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hD (by linarith)) (by positivity)

theorem mean_of_expectations_le (s : Spatial) (q : Parameters)
    (hq : scaleRanges s q) (hm : MeshMeanBoundStatement s)
    (y : SFLean.Full.Defs.Paths.R3) :
    (meshCount q : ℝ)⁻¹ * ∑ j, (∫ w, meshCubic q j w ∂motion (delta q) y) ≤
      s.Creg/256 := by
  have hn : (0 : ℝ) < meshCount q := by
    dsimp [meshCount]
    exact_mod_cast Nat.mul_pos (by norm_num : 0 < 2) hq.2.1
  calc
    _ ≤ (meshCount q : ℝ)⁻¹ * ∑ _j : Fin (meshCount q), s.Creg/256 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hm q hq y j).2)
        (by positivity)
    _ = s.Creg/256 := by simp [ne_of_gt hn]

theorem marginMean_cover (s : Spatial) (q : Parameters) (hCreg : 0 < s.Creg)
    (hq : scaleRanges s q) (hm : MeshMeanBoundStatement s)
    (y : SFLean.Full.Defs.Paths.R3) (k : ℕ) :
    {z | marginBad s q 1 z} ⊆
      {z | (s.Creg/32)^(2*k) ≤
        |(meshCount q : ℝ)⁻¹ * ∑ j, meshCentered q y j z|^(2*k)} := by
  intro z hz
  have hbad : s.Creg/16 < (meshCount q : ℝ)⁻¹ * ∑ j, meshCubic q j z := by
    simpa [marginBad] using hz
  have hmean := mean_of_expectations_le s q hq hm y
  have hcenter : (meshCount q : ℝ)⁻¹ * ∑ j, meshCentered q y j z =
      (meshCount q : ℝ)⁻¹ * ∑ j, meshCubic q j z -
      (meshCount q : ℝ)⁻¹ * ∑ j, (∫ w, meshCubic q j w ∂motion (delta q) y) := by
    simp only [meshCentered, Finset.sum_sub_distrib, mul_sub]
  change (s.Creg/32)^(2*k) ≤ _
  refine pow_le_pow_left₀ (by positivity) ?_ (2*k)
  apply le_trans _ (le_abs_self _)
  rw [hcenter]
  linarith

theorem MarginMeanStatement_holds : SFLean.Full.Contrib.AFC.MarginMeanStatement := by
  intro s hs _hr hm hc t a ht ha
  obtain ⟨k, hk⟩ := exists_nat_gt a
  have hkpos : 0 < k := by exact_mod_cast (lt_trans ha hk)
  have hak : a ≤ 2*(k : ℝ) := by linarith
  obtain ⟨Cm, Dm, hCm, hDm, hmoment⟩ := hc t ht k hkpos
  let A : ℝ := (2*s.alpha0)^2/t
  let b : ℝ := s.Creg/32
  have hA : 0 < A := by
    dsimp [A]
    apply div_pos _ ht
    exact sq_pos_of_pos (by linarith [hs.1])
  have hb : 0 < b := by dsimp [b]; linarith [hs.2.2.2.2.2.2]
  refine ⟨Cm*A^k/b^(2*k), max 3 Dm, by positivity,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro q hqt hqa hD hq y
  have hD3 : 3 ≤ density q := (le_max_left _ _).trans hD
  have hD1 : 1 ≤ density q := by linarith
  obtain ⟨hi, hi_bound⟩ := hmoment q hqt hqa ((le_max_right _ _).trans hD) hq y
  change Integrable (fun z =>
    |(meshCount q : ℝ)⁻¹ * ∑ j, meshCentered q y j z|^(2*k))
      (motion (delta q) y) at hi
  change (∫ z, |(meshCount q : ℝ)⁻¹ * ∑ j, meshCentered q y j z|^(2*k)
    ∂motion (delta q) y) ≤ Cm*(halfMesh q : ℝ)^(-(k : ℝ)) at hi_bound
  have hmesh : (halfMesh q : ℝ)^(-(k : ℝ)) ≤ A^k*density q^(-a) := by
    simpa only [A, hqt] using halfMesh_moment_le s q hs hqa hD1
      (by simpa only [hqt] using ht) hq k a hak
  calc
    _ ≤ motion (delta q) y {z | b^(2*k) ≤
        |(meshCount q : ℝ)⁻¹ * ∑ j, meshCentered q y j z|^(2*k)} :=
      measure_mono (marginMean_cover s q hs.2.2.2.2.2.2 hq hm y k)
    _ ≤ ENNReal.ofReal ((∫ z,
        |(meshCount q : ℝ)⁻¹ * ∑ j, meshCentered q y j z|^(2*k)
          ∂motion (delta q) y) / b^(2*k)) :=
      nonnegative_markov _ hi (fun _ => by positivity) (pow_pos hb _)
    _ ≤ ENNReal.ofReal ((Cm*A^k/b^(2*k))*density q^(-a)) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (Cm*(halfMesh q : ℝ)^(-(k : ℝ)))/b^(2*k) :=
          div_le_div_of_nonneg_right hi_bound (pow_pos hb _).le
        _ ≤ (Cm*(A^k*density q^(-a)))/b^(2*k) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmesh hCm.le)
            (pow_pos hb _).le
        _ = _ := by ring

end SFLean.Full.W.AFC09
