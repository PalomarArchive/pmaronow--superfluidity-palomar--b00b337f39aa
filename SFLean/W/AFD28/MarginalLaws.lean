module

public import SFLean.Full.Contrib.AFD28.KernelPosition
public import SFLean.W.AFD28.Coordinates
public import SFLean.W.AFD28.FieldAlgebra
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD28
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem stateValid_spectral {g : Geometry} {n : ℕ} {r : ℝ} {O : Set Point}
    {σ : State g n} (hσ : stateValid r O σ) : spectralStateValid σ :=
  ⟨hσ.1, hσ.2.1, fun k hk => (hσ.2.2.1 k hk).2, hσ.2.2.2⟩

theorem sectorFactor_measurable {g : Geometry} {O : Set Point} {J : ℕ}
    {m : Masks} (hm : masksValid g O m) (j : ℕ) :
    Measurable (sectorFactor (J:=J) m j) := by
  obtain ⟨L, hi, ho⟩ := hm.1
  unfold sectorFactor
  apply Finset.measurable_prod
  intro i _
  split_ifs
  · exact hi.continuous.measurable.comp (measurable_pi_apply i)
  · exact ho.continuous.measurable.comp (measurable_pi_apply i)

theorem sectorFactor_abs_le_one {g : Geometry} {O : Set Point} {J : ℕ}
    {m : Masks} (hm : masksValid g O m) (j : ℕ) (X : Config J) :
    |sectorFactor m j X| ≤ 1 := by
  have hb := (THW063.subsetMask_bounds hm
    (Finset.univ.filter (fun i : Fin J => i.val < j)) X).2
  rw [← THW063.sectorFactor_sq] at hb
  nlinarith [sq_abs (sectorFactor m j X), abs_nonneg (sectorFactor m j X)]

theorem weighted_map_expect {g : Geometry} {J n k : ℕ}
    (e : Config n × Config k ≃ᵐ Config J) (σ : State g J) (ρ : State g n)
    (B : Config J → ℝ) (hB : Measurable B) {c w : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w)
    (hlaw : ENNReal.ofReal w • positionLaw ρ =
      Measure.map (fun X => (e.symm X).1)
        ((positionLaw σ).withDensity (fun X => ENNReal.ofReal (c * B X ^ 2))))
    (F : Config n → ℝ) (hF : Measurable F) :
    w * expect ρ F = c * expect σ (fun X => B X ^ 2 * F (e.symm X).1) := by
  have he := congrArg (fun μ : Measure (Config n) => ∫ X, F X ∂μ) hlaw
  rw [integral_smul_measure, ENNReal.toReal_ofReal hw, smul_eq_mul,
    integral_map_of_stronglyMeasurable e.symm.measurable.fst hF.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (by fun_prop : Measurable (fun X => ENNReal.ofReal (c * B X ^ 2)))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg hc (sq_nonneg _)), smul_eq_mul] at he
  simpa only [expect, mul_assoc, integral_const_mul] using he

theorem inside_field_of_kernel_position
    (h : SFLean.Full.Contrib.AFD28.KernelPositionMarginalStatement)
    (p : Parameters) {J : ℕ} {O : Set Point} {m : Masks} (σ : State p.geometry J)
    (l : LocalizationData p.geometry J) (hm : masksValid p.geometry O m)
    (hσ : stateValid (radius p) univ σ) (hl : localizationRelation σ m l)
    (hv : localizationValid p O l) (j : Fin (J+1)) (hj : 0 < l.weight j)
    {W : Point → ℝ} (hW : boundedField W) :
    l.weight j * expect (l.inside j) (particleSum W) =
      (Nat.choose J j.val : ℝ) * expect σ
        (fun X => sectorFactor m j.val X ^ 2 *
          particleSum W (firstConfig (n:=j.val) (by omega) X)) := by
  have hjJ : j.val ≤ J := Nat.le_of_lt_succ j.isLt
  have hc : 0 < (Nat.choose J j.val : ℝ) := by exact_mod_cast Nat.choose_pos hjJ
  have hrel := (hl.2 j hj).1
  have hlaw := h p.geometry J j.val (J-j.val) (joinEquiv hjJ)
    (joinEquiv_preserving p.geometry hjJ) σ (l.inside j) (sectorFactor m j.val)
    (Nat.choose J j.val) (l.weight j) (stateValid_spectral hσ)
    (stateValid_spectral (hv.2.2 j hj).1) (sectorFactor_measurable hm j.val)
    ⟨1, sectorFactor_abs_le_one hm j.val⟩ hc hj hrel
  exact weighted_map_expect (joinEquiv hjJ) σ (l.inside j) (sectorFactor m j.val)
    (sectorFactor_measurable hm j.val) hc.le hj.le hlaw (particleSum W)
    (Finset.measurable_sum _ fun i _ => hW.1.comp (measurable_pi_apply i))

theorem outside_field_of_kernel_position
    (h : SFLean.Full.Contrib.AFD28.KernelPositionMarginalStatement)
    (p : Parameters) {J : ℕ} {O : Set Point} {m : Masks} (σ : State p.geometry J)
    (l : LocalizationData p.geometry J) (hm : masksValid p.geometry O m)
    (hσ : stateValid (radius p) univ σ) (hl : localizationRelation σ m l)
    (hv : localizationValid p O l) (j : Fin (J+1)) (hj : 0 < l.weight j)
    {W : Point → ℝ} (hW : boundedField W) :
    l.weight j * expect (l.outside j) (particleSum W) =
      (Nat.choose J j.val : ℝ) * expect σ
        (fun X => sectorFactor m j.val X ^ 2 *
          particleSum W (lastConfig (n:=j.val) (by omega) X)) := by
  have hjJ : j.val ≤ J := Nat.le_of_lt_succ j.isLt
  let e : Config (J-j.val) × Config j.val ≃ᵐ Config J :=
    MeasurableEquiv.prodComm.trans (joinEquiv hjJ)
  have := THW008.configLaw_sigmaFinite p.geometry j.val
  have := THW008.configLaw_sigmaFinite p.geometry (J-j.val)
  have he : MeasurePreserving e
      ((configLaw p.geometry (J-j.val)).prod (configLaw p.geometry j.val))
      (configLaw p.geometry J) :=
    (joinEquiv_preserving p.geometry hjJ).comp Measure.measurePreserving_swap
  have hc : 0 < (Nat.choose J j.val : ℝ) := by exact_mod_cast Nat.choose_pos hjJ
  have hrel := (hl.2 j hj).2
  have hlaw := h p.geometry J (J-j.val) j.val e he σ (l.outside j)
    (sectorFactor m j.val) (Nat.choose J j.val) (l.weight j) (stateValid_spectral hσ)
    (stateValid_spectral (hv.2.2 j hj).2.2.2.1) (sectorFactor_measurable hm j.val)
    ⟨1, sectorFactor_abs_le_one hm j.val⟩ hc hj hrel
  exact weighted_map_expect e σ (l.outside j) (sectorFactor m j.val)
    (sectorFactor_measurable hm j.val) hc.le hj.le hlaw (particleSum W)
    (Finset.measurable_sum _ fun i _ => hW.1.comp (measurable_pi_apply i))

end SFLean.Full.W.AFD28
