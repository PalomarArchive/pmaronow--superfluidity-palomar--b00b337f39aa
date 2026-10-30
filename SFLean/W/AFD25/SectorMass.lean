module

public import SFLean.Full.Contrib.AFD25.KernelStatements
public import SFLean.W.THW071.ColorSectorIsometry
public import SFLean.W.THW072.SectorWeights
public import SFLean.W.THW063.Count
public import SFLean.W.THW023.StateLaw

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD25
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem sectorWeight_sum {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point}
    {m : Masks} (σ : State g J) (hσ : stateValid r univ σ)
    (hm : masksValid g O m) : (∑ j, THW072.sectorWeight σ m j) = 1 := by
  have := THW023.positionLaw_probability σ hσ
  have hsum : (∑ j, THW072.sectorWeight σ m j) =
      ∑ A ∈ (Finset.univ : Finset (Fin J)).powerset, expect σ (THW063.subsetMask m A) := by
    have he (A : Finset (Fin J)) := THW063.subsetMask_expect σ hσ m A
      (THW063.subsetMask_integrable hm σ hσ A)
    simp_rw [he]
    rw [Finset.sum_powerset_apply_card
      (fun k : ℕ => expect σ (fun X => sectorFactor m k X ^ 2))]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [hsum]
  simp only [expect]
  rw [← integral_finsetSum _ (fun A _ => THW063.subsetMask_integrable hm σ hσ A)]
  have he : (fun X : Config J =>
      ∑ A ∈ (Finset.univ : Finset (Fin J)).powerset, THW063.subsetMask m A X) =
      fun _ => (1 : ℝ) := by
    funext X
    exact (THW063.subset_partition_moments
      (fun i : Fin J => m.inside (X i) ^ 2) (fun i => m.outside (X i) ^ 2)
      (fun i => hm.2.2.2.1 (X i)) Finset.univ).1
  rw [he]
  simp

theorem sectorVector_mass {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point}
    {m : Masks} (σ : State g J) (hσ : stateValid r univ σ)
    (hm : masksValid g O m) (j : Fin (J+1)) :
    HasSum (fun k => σ.weight k *
      ‖THW071.colorSectorMap hm j (σ.vector k).1‖ ^ 2) (THW072.sectorWeight σ m j) := by
  let V := THW071.colorSectorMap hm j
  have hs : Summable (fun k => σ.weight k * ‖V (σ.vector k).1‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg (hσ.1 k) (sq_nonneg _))
      (f := fun k => ‖V‖ ^ 2 * σ.weight k)
    · intro k
      by_cases hk : 0 < σ.weight k
      · have h := V.le_opNorm (σ.vector k).1
        rw [(hσ.2.2.1 k hk).2, mul_one] at h
        have hh := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) h 2) (hσ.1 k)
        simpa only [mul_comm] using hh
      · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
        simp [hz]
    · exact hσ.2.1.summable.mul_left _
  apply hs.hasSum_iff.mpr
  have hf := (THW023.StateLawStatement_holds g r J univ σ hσ).2
    (fun X => sectorFactor m j.val X ^ 2)
    ((THW072.sectorFactor_continuous hm j.val).pow 2).measurable
    ⟨1, fun X => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact THW072.sectorFactor_sq_le_one hm _ X⟩
  have hnorm (k : ℕ) : ‖V (σ.vector k).1‖ ^ 2 =
      (Nat.choose J j.val : ℝ) *
        ∫ X, sectorFactor m j.val X ^ 2 * ‖(σ.vector k).1 X‖ ^ 2 ∂configLaw g J := by
    rw [THW071.colorSectorMap_norm_sq, THW071.colorMultiplier_norm_sq]
    simp only [THW071.colorFactor_firstLabels]
  simp_rw [hnorm]
  change _ = (Nat.choose J j.val : ℝ) * expect σ (fun X => sectorFactor m j.val X ^ 2)
  rw [hf.2, ← tsum_mul_left]
  apply tsum_congr
  intro k
  ring

def normalizedSector {g : Geometry} {J : ℕ}
    (σ : State g J) (m : Masks) (j : Fin (J+1))
    (_hw : 0 < THW072.sectorWeight σ m j) (k : ℕ) (X : Config J) : ℂ :=
  (Real.sqrt (σ.weight k / THW072.sectorWeight σ m j) : ℂ) *
    (Real.sqrt (Nat.choose J j.val) : ℂ) * (sectorFactor m j.val X : ℂ) * (σ.vector k).1 X

theorem normalizedSector_memLp {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    (σ : State g J) (hm : masksValid g O m) (j : Fin (J+1))
    (hw : 0 < THW072.sectorWeight σ m j) (k : ℕ) :
    MemLp (normalizedSector σ m j hw k) 2 (configLaw g J) := by
  let u : Scalar g J := (Real.sqrt (σ.weight k / THW072.sectorWeight σ m j) : ℂ) •
    THW071.colorSectorMap hm j (σ.vector k).1
  apply MemLp.ae_eq (hf_Lp := Lp.memLp u)
  filter_upwards [Lp.coeFn_smul
    (Real.sqrt (σ.weight k / THW072.sectorWeight σ m j) : ℂ)
      (THW071.colorSectorMap hm j (σ.vector k).1),
    THW071.colorSectorMap_coe hm j (σ.vector k).1] with X hX hY
  rw [hX, Pi.smul_apply, smul_eq_mul, hY]
  unfold normalizedSector
  ring

theorem normalizedSector_hasSum {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point}
    {m : Masks} (σ : State g J) (hσ : stateValid r univ σ)
    (hm : masksValid g O m) (j : Fin (J+1))
    (hw : 0 < THW072.sectorWeight σ m j) :
    HasSum (fun k => ‖(normalizedSector_memLp σ hm j hw k).toLp
      (normalizedSector σ m j hw k)‖ ^ 2) 1 := by
  have he (k : ℕ) : (normalizedSector_memLp σ hm j hw k).toLp (normalizedSector σ m j hw k) =
      (Real.sqrt (σ.weight k / THW072.sectorWeight σ m j) : ℂ) •
        THW071.colorSectorMap hm j (σ.vector k).1 := by
    apply Lp.ext
    filter_upwards [(normalizedSector_memLp σ hm j hw k).coeFn_toLp,
      Lp.coeFn_smul (Real.sqrt (σ.weight k / THW072.sectorWeight σ m j) : ℂ)
        (THW071.colorSectorMap hm j (σ.vector k).1),
      THW071.colorSectorMap_coe hm j (σ.vector k).1] with X hX hY hZ
    rw [hX, hY, Pi.smul_apply, smul_eq_mul, hZ]
    unfold normalizedSector
    ring
  have hn (k : ℕ) : ‖(normalizedSector_memLp σ hm j hw k).toLp
      (normalizedSector σ m j hw k)‖ ^ 2 =
      (σ.weight k * ‖THW071.colorSectorMap hm j (σ.vector k).1‖ ^ 2) /
        THW072.sectorWeight σ m j := by
    rw [he, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (div_nonneg (hσ.1 k) hw.le)]
    ring
  simp_rw [hn]
  simpa only [div_self (ne_of_gt hw)] using (sectorVector_mass σ hσ hm j).div_const
    (THW072.sectorWeight σ m j)

end SFLean.Full.W.AFD25
