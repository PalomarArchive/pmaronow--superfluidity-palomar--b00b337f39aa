module

public import SFLean.Full.Thermal.Spatial.Localization
public import OAI.Analysis.HardSphere.Geometry.NormSqIntegral
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW071
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def colorFactor {J : ℕ} (m : Masks) (s : Finset (Fin J)) (X : Config J) : ℝ :=
  ∏ i, if i ∈ s then m.inside (X i) else m.outside (X i)

def firstLabels (J j : ℕ) : Finset (Fin J) :=
  Finset.univ.filter (fun i => i.val < j)

lemma colorFactor_firstLabels {J : ℕ} (m : Masks) (j : ℕ) (X : Config J) :
    colorFactor m (firstLabels J j) X = sectorFactor m j X := by
  simp [colorFactor, firstLabels, sectorFactor]

lemma firstLabels_card {J j : ℕ} (hj : j ≤ J) : (firstLabels J j).card = j := by
  have he : firstLabels J j = Finset.univ.map (Fin.castLEEmb hj) := by
    ext i
    simp only [firstLabels, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Fin.coe_castLEEmb, true_and]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, by ext; rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.isLt
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma colorFactor_continuous {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (s : Finset (Fin J)) :
    Continuous (colorFactor m s) := by
  obtain ⟨L, hi, ho⟩ := hm.1
  apply continuous_finsetProd
  intro i _
  split_ifs
  · exact hi.continuous.comp (continuous_apply i)
  · exact ho.continuous.comp (continuous_apply i)

lemma colorFactor_abs_le_one {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (s : Finset (Fin J)) (X : Config J) :
    |colorFactor m s X| ≤ 1 := by
  rw [colorFactor, Finset.abs_prod]
  apply Finset.prod_le_one₀
  · intro i _
    exact abs_nonneg _
  · intro i _
    have h := hm.2.2.2.1 (X i)
    have hi : |m.inside (X i)| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp
      (by nlinarith [sq_nonneg (m.outside (X i))])
    have ho : |m.outside (X i)| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp
      (by nlinarith [sq_nonneg (m.inside (X i))])
    split_ifs <;> assumption

lemma colorFactor_memLp {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (s : Finset (Fin J)) :
    MemLp (fun X => (colorFactor m s X : ℂ)) ∞ (configLaw g J) := by
  apply memLp_top_of_bound
    (Complex.continuous_ofReal.comp (colorFactor_continuous hm s)).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun X => by
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using
      colorFactor_abs_le_one hm s X

def colorMultiplier {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (s : Finset (Fin J)) :
    Scalar g J →L[ℂ] Scalar g J :=
  OAI.L2Multiplier.clm _ (colorFactor_memLp hm s)

lemma colorMultiplier_coe {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (s : Finset (Fin J)) (u : Scalar g J) :
    colorMultiplier hm s u =ᵐ[configLaw g J]
      (fun X => (colorFactor m s X : ℂ) * u X) :=
  OAI.L2Multiplier.coe_clm _ _ _

lemma colorMultiplier_norm_sq {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (s : Finset (Fin J)) (u : Scalar g J) :
    ‖colorMultiplier hm s u‖ ^ 2 =
      ∫ X, colorFactor m s X ^ 2 * ‖u X‖ ^ 2 ∂configLaw g J := by
  rw [OAI.IndicatorStrong.norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [colorMultiplier_coe hm s u] with X hX
  rw [hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma colorFactor_integrable {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (s : Finset (Fin J)) (u : Scalar g J) :
    Integrable (fun X => colorFactor m s X ^ 2 * ‖u X‖ ^ 2) (configLaw g J) := by
  apply ((Lp.memLp (colorMultiplier hm s u)).integrable_norm_pow (by norm_num)).congr
  filter_upwards [colorMultiplier_coe hm s u] with X hX
  rw [hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma colorFactor_split {J : ℕ} (m : Masks) (s : Finset (Fin J)) (X : Config J) :
    colorFactor m s X = (∏ i ∈ s, m.inside (X i)) * ∏ i ∈ sᶜ, m.outside (X i) := by
  rw [colorFactor, Finset.prod_ite]
  congr 1 <;> congr 1 <;> ext i <;> simp

lemma colorFactor_partition {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (X : Config J) :
    (∑ s : Finset (Fin J), colorFactor m s X ^ 2) = 1 := by
  simp_rw [colorFactor_split, mul_pow, ← Finset.prod_pow]
  rw [← Fintype.prod_add]
  simp only [hm.2.2.2.1, Finset.prod_const_one]

lemma colorMultiplier_partition {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (u : Scalar g J) :
    (∑ s : Finset (Fin J), ‖colorMultiplier hm s u‖ ^ 2) = ‖u‖ ^ 2 := by
  simp_rw [colorMultiplier_norm_sq]
  rw [← integral_finsetSum _ (fun s _ => colorFactor_integrable hm s u),
    OAI.IndicatorStrong.norm_sq_integral]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun X => by
    change (∑ s : Finset (Fin J), colorFactor m s X ^ 2 * ‖u X‖ ^ 2) = ‖u X‖ ^ 2
    rw [← Finset.sum_mul, colorFactor_partition hm, one_mul]

lemma colorFactor_permute {J : ℕ} (m : Masks) (s : Finset (Fin J))
    (π : Equiv.Perm (Fin J)) (X : Config J) :
    colorFactor m s (fun i => X (π i)) = colorFactor m (s.map π.toEmbedding) X := by
  unfold colorFactor
  rw [← Equiv.prod_comp π
    (fun i => if i ∈ s.map π.toEmbedding then m.inside (X i) else m.outside (X i))]
  apply Finset.prod_congr rfl
  intro i _
  simp

lemma pointLaw_sigmaFinite (g : Geometry) : SigmaFinite (pointLaw g) := by
  have : SigmaFinite realLaw := by unfold realLaw; infer_instance
  cases g <;> dsimp [pointLaw, euclideanLaw] <;> infer_instance

lemma configPermutation_measurePreserving (g : Geometry) (J : ℕ)
    (π : Equiv.Perm (Fin J)) :
    MeasurePreserving (fun X : Config J => fun i => X (π i))
      (configLaw g J) (configLaw g J) := by
  have : SigmaFinite (pointLaw g) := pointLaw_sigmaFinite g
  have he :
      (MeasurableEquiv.piCongrLeft (fun _ : Fin J => Point) π.symm : Config J → Config J) =
        fun X i => X (π i) := by
    funext X i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  rw [← he]
  exact measurePreserving_piCongrLeft (fun _ : Fin J => pointLaw g) π.symm

lemma colorMultiplier_norm_eq_map {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (u : Scalar g J)
    (hu : ∀ π : Equiv.Perm (Fin J),
      (fun X => u (fun i => X (π i))) =ᵐ[configLaw g J] u)
    (s : Finset (Fin J)) (π : Equiv.Perm (Fin J)) :
    ‖colorMultiplier hm (s.map π.toEmbedding) u‖ ^ 2 =
      ‖colorMultiplier hm s u‖ ^ 2 := by
  rw [colorMultiplier_norm_sq, colorMultiplier_norm_sq]
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin J => Point) π.symm
  have he : (e : Config J → Config J) = fun X i => X (π i) := by
    funext X i
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hp : MeasurePreserving e (configLaw g J) (configLaw g J) := by
    rw [he]
    exact configPermutation_measurePreserving g J π
  conv_rhs => rw [← hp.integral_comp']
  apply integral_congr_ae
  filter_upwards [hu π] with X hX
  change _ = colorFactor m s (e X) ^ 2 * ‖u (e X)‖ ^ 2
  rw [he, colorFactor_permute, hX]

lemma colorMultiplier_norm_eq_of_card {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (u : Scalar g J)
    (hu : ∀ π : Equiv.Perm (Fin J),
      (fun X => u (fun i => X (π i))) =ᵐ[configLaw g J] u)
    (s t : Finset (Fin J)) (hst : s.card = t.card) :
    ‖colorMultiplier hm s u‖ ^ 2 = ‖colorMultiplier hm t u‖ ^ 2 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_map_finset_eq s t hst
  rw [← hπ]
  exact (colorMultiplier_norm_eq_map hm u hu s π).symm

lemma colorMultiplier_numberSectors {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (u : Scalar g J)
    (hu : ∀ π : Equiv.Perm (Fin J),
      (fun X => u (fun i => X (π i))) =ᵐ[configLaw g J] u) :
    (∑ j : Fin (J+1), (Nat.choose J j.val : ℝ) *
      ‖colorMultiplier hm (firstLabels J j.val) u‖ ^ 2) = ‖u‖ ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    (Nat.choose J j : ℝ) * ‖colorMultiplier hm (firstLabels J j) u‖ ^ 2) (J+1)]
  rw [← colorMultiplier_partition hm u]
  symm
  calc
    (∑ s : Finset (Fin J), ‖colorMultiplier hm s u‖ ^ 2) =
        ∑ s ∈ (Finset.univ : Finset (Fin J)).powerset,
          ‖colorMultiplier hm s u‖ ^ 2 := by simp
    _ = ∑ j ∈ Finset.range (J+1), ∑ s ∈ (Finset.univ : Finset (Fin J)).powersetCard j,
          ‖colorMultiplier hm s u‖ ^ 2 := by
      simpa using Finset.sum_powerset (Finset.univ : Finset (Fin J))
        (fun s => ‖colorMultiplier hm s u‖ ^ 2)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjJ : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hs (s : Finset (Fin J))
          (hs : s ∈ (Finset.univ : Finset (Fin J)).powersetCard j) :
          ‖colorMultiplier hm s u‖ ^ 2 =
            ‖colorMultiplier hm (firstLabels J j) u‖ ^ 2 := by
        apply colorMultiplier_norm_eq_of_card hm u hu
        rw [(Finset.mem_powersetCard.mp hs).2, firstLabels_card hjJ]
      rw [Finset.sum_congr rfl hs]
      simp [Finset.card_powersetCard]

end SFLean.Full.W.THW071
