module

public import SFLean.Full.Routes.NominalNodes
public import OAI.Analysis.HardSphere.Paths.NearPotential
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW054

open SFLean.Full.Routes

theorem revealed_le (u : ℕ) : revealed u ≤ (inferInstance : MeasurableSpace Noise) := by
  refine iSup_le fun q => iSup_le fun _ => ?_
  exact (measurable_pi_apply q).comap_le

theorem revealed_mono : Monotone revealed := by
  intro u v huv
  refine iSup_le fun q => iSup_le fun hq => ?_
  exact le_iSup_of_le q (le_iSup_of_le (lt_of_lt_of_le hq huv) le_rfl)

theorem revealed_le_invariants (u l b : ℕ) (hub : u ≤ b * 2^l)
    (j : Fin 2) (t : unitInterval) :
    revealed u ≤ MeasurableSpace.invariants
      (fun ω : Noise => Function.update ω (j,l,b) t) := by
  refine iSup_le fun q => iSup_le fun hq => ?_
  apply Measurable.comap_le
  apply MeasurableSpace.measurable_invariants_dom.mpr
  refine ⟨measurable_pi_apply q, ?_⟩
  intro s hs
  have hne : q ≠ (j,l,b) := by
    intro he
    subst q
    exact (not_lt_of_ge hub) hq
  simp only [Function.comp_def, Function.update_of_ne hne]

theorem revealed_set_update (u l b : ℕ) (hub : u ≤ b * 2^l)
    {A : Set Noise} (hA : MeasurableSet[revealed u] A)
    (j : Fin 2) (ω : Noise) (t : unitInterval) :
    Function.update ω (j,l,b) t ∈ A ↔ ω ∈ A := by
  have hinv := (revealed_le_invariants u l b hub j t) A hA
  change MeasurableSet A ∧ _ = _ at hinv
  exact Set.ext_iff.mp hinv.2 ω

theorem indicator_pastInvariant (u : ℕ) {A : Set Noise}
    (hA : MeasurableSet[revealed u] A) :
    OAI.HardSphere.DyadicSkeleton.PastInvariant u
      (A.indicator fun _ => (1 : ℝ≥0∞)) := by
  intro j l b hub ω t
  simp only [Set.indicator_apply, revealed_set_update u l b hub hA j ω t]

theorem condExp_le_const_of_setIntegral
    {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : MeasurableSpace Ω} (hF : F ≤ m) {f : Ω → ℝ} (hf : Integrable f μ)
    (c : ℝ)
    (h : ∀ A : Set Ω, MeasurableSet[F] A →
      (∫ z in A, f z ∂μ) ≤ μ.real A * c) :
    ∀ᵐ z ∂μ, condExp F μ f z ≤ c := by
  apply ae_le_of_ae_le_trim (hm := hF)
  apply ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim hF stronglyMeasurable_condExp) (integrable_const c)
  intro A hA _
  rw [← setIntegral_trim hF stronglyMeasurable_condExp hA,
    setIntegral_condExp hF hf hA, setIntegral_const]
  simpa only [Measure.real, trim_measurableSet_eq hF hA, smul_eq_mul] using h A hA

theorem condExp_le_const_of_setLIntegral
    {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : MeasurableSpace Ω} (hF : F ≤ m) {f : Ω → ℝ} (hf : Integrable f μ)
    (hfpos : ∀ z, 0 ≤ f z) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ A : Set Ω, MeasurableSet[F] A →
      (∫⁻ z in A, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal c * μ A) :
    ∀ᵐ z ∂μ, condExp F μ f z ≤ c := by
  let : MeasurableSpace Ω := m
  apply condExp_le_const_of_setIntegral hF hf c
  intro A hA
  have hb := h A hA
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn
    (.of_forall hfpos)] at hb
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A), ← ENNReal.ofReal_mul hc] at hb
  have := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc ENNReal.toReal_nonneg)).mp hb
  simpa only [Measure.real, mul_comm] using this

theorem conditional_nearPotential (u k : ℕ) (hk : 0 < k)
    (y : Fin 2 → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᵐ ω ∂noiseLaw, condExp (revealed u) noiseLaw
      (OAI.HardSphere.DyadicSkeleton.nearPotential (u+k) y R) ω ≤
        (16 * R^2 / cvel^2) * (k : ℝ)^(-(3 : ℝ)/2) := by
  let : IsProbabilityMeasure noiseLaw := by
    change IsProbabilityMeasure OAI.HardSphere.DyadicSkeleton.law
    infer_instance
  have hm := OAI.HardSphere.DyadicSkeleton.measurable_nearPotential (u+k) y R
  have hpos := OAI.HardSphere.DyadicSkeleton.nearPotential_nonneg (u+k) y R
  have hbound := OAI.HardSphere.DyadicSkeleton.nearPotential_le_one (u+k) y R
  have hint : Integrable (OAI.HardSphere.DyadicSkeleton.nearPotential (u+k) y R)
      noiseLaw := by
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    exact .of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hpos ω)]; exact hbound ω
  apply condExp_le_const_of_setLIntegral (revealed_le u) hint hpos _ (by positivity)
  intro A hA
  have hAm := revealed_le u A hA
  have hb := OAI.HardSphere.DyadicSkeleton.weighted_gap_concentration u k hk y R hR
    (A.indicator fun _ => (1 : ℝ≥0∞)) (measurable_const.indicator hAm)
    (indicator_pastInvariant u hA)
  have he : (fun ω : Noise => A.indicator (fun _ => (1 : ℝ≥0∞)) ω *
      OAI.HardSphere.DyadicSkeleton.nearTest (u+k) y R ω) =
      A.indicator (OAI.HardSphere.DyadicSkeleton.nearTest (u+k) y R) := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [he] at hb
  change (∫⁻ z in A, ENNReal.ofReal
    (OAI.HardSphere.DyadicSkeleton.nearPotential (u+k) y R z)
      ∂OAI.HardSphere.DyadicSkeleton.law) ≤
    ENNReal.ofReal ((16 * R^2 / OAI.HardSphere.DyadicSkeleton.cvel^2) *
      (k : ℝ)^(-(3 : ℝ)/2)) * OAI.HardSphere.DyadicSkeleton.law A
  simpa only [OAI.HardSphere.DyadicSkeleton.nearPotential_cast, lintegral_indicator hAm,
    lintegral_one, Measure.restrict_apply_univ] using hb

theorem floor_position_measurable (v : ℕ) :
    Measurable (fun ω : Noise => fun j : Fin 2 => ⌊position ω j v / 8⌋) := by
  apply Measurable.of_eval
  intro j
  exact ((OAI.HardSphere.DyadicSkeleton.measurable_position j v).div_const 8).floor

theorem floor_indicator_le_nearPotential (v : ℕ) (w : Fin 2 → ℤ) (ω : Noise) :
    (if (fun j => ⌊position ω j v / 8⌋) = w then (1 : ℝ) else 0) ≤
      OAI.HardSphere.DyadicSkeleton.nearPotential v (fun j => 8 * (w j : ℝ)) 8 ω := by
  split_ifs with hw
  · have hj (j : Fin 2) : |position ω j v - 8 * (w j : ℝ)| ≤ 8 := by
      have he := congrFun hw j
      have hlo := Int.floor_le (position ω j v / 8)
      have hhi := Int.lt_floor_add_one (position ω j v / 8)
      rw [he] at hlo hhi
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have ht : OAI.HardSphere.DyadicSkeleton.transverseDistance v
        (fun j => 8 * (w j : ℝ)) ω ≤ 8 := max_le (hj 0) (hj 1)
    simp only [OAI.HardSphere.DyadicSkeleton.nearPotential,
      OAI.HardSphere.DyadicSkeleton.nearTest_eq_one v _ 8 ω ht,
      ENNReal.toReal_one, le_refl]
  · exact OAI.HardSphere.DyadicSkeleton.nearPotential_nonneg _ _ _ _

theorem conditional_floor (u k : ℕ) (hk : 0 < k) (w : Fin 2 → ℤ) :
    ∀ᵐ ω ∂noiseLaw, condExp (revealed u) noiseLaw
      (fun z => if (fun j => ⌊position z j (u+k)/8⌋) = w then (1 : ℝ) else 0) ω ≤
        (1024 / cvel^2) * (k : ℝ)^(-(3 : ℝ)/2) := by
  let : IsProbabilityMeasure noiseLaw := by
    change IsProbabilityMeasure OAI.HardSphere.DyadicSkeleton.law
    infer_instance
  have hi : Integrable (fun z : Noise =>
      if (fun j => ⌊position z j (u+k)/8⌋) = w then (1 : ℝ) else 0) noiseLaw := by
    apply ((integrable_const (μ := noiseLaw) (1 : ℝ)).indicator
      ((floor_position_measurable (u+k)) (measurableSet_singleton w))).congr
    filter_upwards with z
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
  have hn : Integrable
      (OAI.HardSphere.DyadicSkeleton.nearPotential (u+k) (fun j => 8 * (w j : ℝ)) 8)
        noiseLaw := by
    apply (integrable_const (1 : ℝ)).mono'
      (OAI.HardSphere.DyadicSkeleton.measurable_nearPotential _ _ _).aestronglyMeasurable
    exact .of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (OAI.HardSphere.DyadicSkeleton.nearPotential_nonneg _ _ _ _)]
      exact OAI.HardSphere.DyadicSkeleton.nearPotential_le_one _ _ _ _
  have hm := condExp_mono (m := revealed u) hi hn
    (.of_forall (floor_indicator_le_nearPotential (u+k) w))
  filter_upwards [hm, conditional_nearPotential u k hk (fun j => 8 * (w j : ℝ)) 8 (by norm_num)]
    with ω hω hω'
  exact hω.trans (by norm_num at hω' ⊢; exact hω')

theorem condExp_countable_test
    {Ω I : Type} [m : MeasurableSpace Ω] [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : MeasurableSpace Ω} (hF : F ≤ m) {W : Ω → I}
    (hW : @Measurable Ω I m inferInstance W)
    (a : I → Ω → ℝ) (ha : ∀ i, Measurable[F] (a i))
    (hapos : ∀ i z, 0 ≤ a i z) (C d : ℝ) (hd : 0 ≤ d)
    (hsum : ∀ z, Summable (fun i => a i z) ∧ (∑' i, a i z) ≤ C)
    (hatom : ∀ i, ∀ᵐ z ∂μ,
      condExp F μ (fun y => if W y = i then (1 : ℝ) else 0) z ≤ d) :
    ∀ᵐ z ∂μ, condExp F μ (fun y => a (W y) y) z ≤ d * C := by
  let : MeasurableSpace Ω := m
  let f : I → Ω → ℝ := fun i z => a i z * if W z = i then 1 else 0
  have hC (z : Ω) : 0 ≤ C :=
    (tsum_nonneg fun i => hapos i z).trans (hsum z).2
  have hbound (i : I) (z : Ω) : a i z ≤ C :=
    (Summable.le_tsum (hsum z).1 i (fun j _ => hapos j z)).trans (hsum z).2
  have hmeas (i : I) : @Measurable Ω ℝ m inferInstance (f i) := by
    exact ((ha i).mono hF le_rfl).mul
      (measurable_const.piecewise (hW (measurableSet_singleton i)) measurable_const)
  have hnonneg (i : I) (z : Ω) : 0 ≤ f i z := by
    dsimp [f]
    split_ifs
    · simpa using hapos i z
    · simp
  have hfbound (i : I) (z : Ω) : f i z ≤ C := by
    dsimp [f]
    split_ifs
    · simpa using hbound i z
    · simpa using hC z
  have hint (i : I) : Integrable (f i) μ := by
    apply (integrable_const C).mono' (hmeas i).aestronglyMeasurable
    exact .of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg i z)]; exact hfbound i z
  have hsingle (z : Ω) : (∑' i, f i z) = a (W z) z := by
    rw [tsum_eq_single (W z)]
    · simp [f]
    · intro i hi
      simp [f, Ne.symm hi]
  have hfsum (z : Ω) : Summable (fun i => f i z) := by
    apply summable_of_ne_finset_zero (s := {W z})
    intro i hi
    simp only [Finset.mem_singleton] at hi
    simp [f, Ne.symm hi]
  have hnorm (i : I) (z : Ω) : ‖f i z‖ₑ = ENNReal.ofReal (f i z) := by
    rw [Real.enorm_eq_ofReal (hnonneg i z)]
  have hfinite : (∑' i, ∫⁻ z, ‖f i z‖ₑ ∂μ) ≠ ∞ := by
    rw [← lintegral_tsum (μ := μ) (fun i => (hmeas i).enorm.aemeasurable)]
    apply ne_top_of_le_ne_top (by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Set.univ) :
      (∫⁻ _ : Ω, ENNReal.ofReal C ∂μ) ≠ ∞)
    apply lintegral_mono
    intro z
    simp_rw [hnorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => hnonneg i z) (hfsum z)]
    exact ENNReal.ofReal_le_ofReal (by rw [hsingle]; exact hbound (W z) z)
  have hce := condExp_tsum (m := F) (fun i => (hmeas i).aestronglyMeasurable) hfinite
  have hformula (i : I) :
      condExp F μ (f i) =ᵐ[μ] fun z => a i z *
        condExp F μ (fun y => if W y = i then (1 : ℝ) else 0) z := by
    exact condExp_mul_of_stronglyMeasurable_left (ha i).stronglyMeasurable
      (hint i) ((integrable_const (1 : ℝ)).indicator (hW (measurableSet_singleton i)))
  have hpos : ∀ᵐ z ∂μ, ∀ i, 0 ≤ condExp F μ (f i) z :=
    ae_all_iff.mpr (fun i => condExp_nonneg (m := F) (.of_forall (hnonneg i)))
  filter_upwards [hce, ae_all_iff.mpr hformula, ae_all_iff.mpr hatom, hpos] with z hz hform hb hp
  simp_rw [hsingle] at hz
  rw [hz]
  have hterm (i : I) : condExp F μ (f i) z ≤ d * a i z := by
    rw [hform i, mul_comm d]
    exact mul_le_mul_of_nonneg_left (hb i) (hapos i z)
  have hs : Summable (fun i => d * a i z) := (hsum z).1.mul_left d
  calc
    (∑' i, condExp F μ (f i) z) ≤ ∑' i, d * a i z :=
      Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le hp hterm hs) hs
    _ = d * ∑' i, a i z := tsum_mul_left
    _ ≤ d * C := mul_le_mul_of_nonneg_left (hsum z).2 hd

end SFLean.Full.W.RTW054
