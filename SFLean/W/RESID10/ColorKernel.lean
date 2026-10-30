module

public import SFLean.W.RESID10.MaskedEnsemble
public import SFLean.W.RESID10.RepresentativeKernel
public import SFLean.W.THW072.SectorWeights

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID10

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem insideRepresentative_measurable {g : Geometry} {J : ℕ} {O : Set Point}
    {m : Masks} (σ : State g J) (hm : masksValid g O m) (j : Fin (J+1)) (w : ℝ) :
    StronglyMeasurable (Function.uncurry (insideRepresentative σ m j w)) := by
  have hj : Measurable (fun zX : (ℕ × Config (J-j.val)) × Config j.val =>
      joinConfig (Nat.le_of_lt_succ j.isLt) zX.2 zX.1.2) :=
    (SFLean.Full.W.THW008.joinConfig_continuous
      (Nat.le_of_lt_succ j.isLt)).measurable.comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hn : Measurable (fun zX : (ℕ × Config (J-j.val)) × Config j.val => zX.1.1) :=
    measurable_fst.comp measurable_fst
  have hs : Measurable (fun nX : ℕ × Config J => (σ.vector nX.1).1 nX.2) :=
    (SFLean.Full.W.THX006.stronglyMeasurable_countable_family
      (fun n => Lp.stronglyMeasurable (σ.vector n).1)).measurable
  apply Measurable.stronglyMeasurable
  exact (((measurable_const.mul
    ((Complex.continuous_ofReal.comp
      (SFLean.Full.W.THW072.sectorFactor_continuous hm j.val)).measurable.comp hj)).mul
    ((measurable_of_countable
      (f := fun n : ℕ => (Real.sqrt (σ.weight n) : ℂ))).comp hn)).mul
        (hs.comp (hn.prodMk hj)))

theorem insideRepresentative_gram {g : Geometry} {J : ℕ} (σ : State g J)
    (hw : ∀ n, 0 ≤ σ.weight n) (m : Masks) (j : Fin (J+1)) {w : ℝ} (hwpos : 0 < w)
    (X Y : Config j.val) (Z : Config (J-j.val)) :
    (∑' n, insideRepresentative σ m j w (n,Z) X *
      star (insideRepresentative σ m j w (n,Z) Y)) =
        sectorKernel σ m j.val (joinConfig (Nat.le_of_lt_succ j.isLt) X Z)
          (joinConfig (Nat.le_of_lt_succ j.isLt) Y Z) / (w : ℂ) := by
  let a : ℂ := Real.sqrt ((Nat.choose J j.val : ℝ) / w)
  let AX := joinConfig (Nat.le_of_lt_succ j.isLt) X Z
  let AY := joinConfig (Nat.le_of_lt_succ j.isLt) Y Z
  have ha : a ^ 2 = (Nat.choose J j.val : ℂ) / (w : ℂ) := by
    dsimp only [a]
    norm_cast
    exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hwpos.le)
  have hs (n : ℕ) : (Real.sqrt (σ.weight n) : ℂ) ^ 2 = (σ.weight n : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hw n)
  calc
    _ = (a ^ 2 * (sectorFactor m j.val AX : ℂ)) * stateKernel σ AX AY *
        (sectorFactor m j.val AY : ℂ) := by
      rw [stateKernel, ← tsum_mul_left, ← tsum_mul_right]
      apply tsum_congr
      intro n
      dsimp only [insideRepresentative, AX, AY, a]
      simp only [map_mul, Complex.star_def, Complex.conj_ofReal]
      calc
        _ = (Real.sqrt ((Nat.choose J j.val : ℝ) / w) : ℂ) ^ 2 *
          (sectorFactor m j.val (joinConfig (Nat.le_of_lt_succ j.isLt) X Z) : ℂ) *
          ((Real.sqrt (σ.weight n) : ℂ) ^ 2 *
            (σ.vector n).1 (joinConfig (Nat.le_of_lt_succ j.isLt) X Z) *
              star ((σ.vector n).1 (joinConfig (Nat.le_of_lt_succ j.isLt) Y Z))) *
          (sectorFactor m j.val (joinConfig (Nat.le_of_lt_succ j.isLt) Y Z) : ℂ) := by
            simp only [Complex.star_def]
            ring
        _ = _ := by rw [hs n]; rfl
    _ = _ := by
      rw [ha]
      dsimp only [sectorKernel, AX, AY]
      ring

theorem inside_covariance_eq {g : Geometry} {J : ℕ} {O : Set Point}
    {m : Masks} {σ : State g J} {l : LocalizationData g J}
    (hm : masksValid g O m) (hσ : spectralStateValid σ)
    (hl : localizationRelation σ m l) (j : Fin (J+1)) (hj : 0 < l.weight j)
    (hτ : densityState (l.inside j))
    {v : ℕ × Config (J-j.val) → Jet g j.val}
    (hv : MemLp v 2 (Measure.count.prod (configLaw g (J-j.val))))
    (hrep : ∀ᵐ z ∂Measure.count.prod (configLaw g (J-j.val)),
      (v z).1 =ᵐ[configLaw g j.val] insideRepresentative σ m j (l.weight j) z) :
    SFLean.Full.W.THX006.covariance (Measure.count.prod (configLaw g (J-j.val)))
      (fun z => (v z).1) = SFLean.Full.W.THX002.stateOperator (l.inside j) := by
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g j.val
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g (J-j.val)
  have hF := insideRepresentative_measurable σ hm j (l.weight j)
  have hint := representative_kernel_integrable hv.fst hF hrep
  apply covariance_eq_stateOperator_of_kernel hv.fst hF hrep hτ
  filter_upwards [(hl.2 j hj).1, hint] with X hX hiX
  filter_upwards [hX, hiX] with Y hY hiY
  rw [integral_count_kernel hiY]
  simp_rw [insideRepresentative_gram σ hσ.1 m j hj X Y]
  rw [integral_div]
  exact hY.2

end SFLean.Full.W.RESID10
