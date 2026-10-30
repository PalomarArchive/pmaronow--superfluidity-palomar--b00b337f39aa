module

public import SFLean.Full.Normal.WeakNodes
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Step 2 of the normal insertion estimate: integrate the shell bound and normalize. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX041

open SFLean.Full.Operators SFLean.Full.Normal

theorem circleLaw_finite (L : Length) : IsFiniteMeasure (circleLaw L) := by
  have : IsFiniteMeasureOnCompacts realLebesgue := by
    dsimp [realLebesgue]
    infer_instance
  have : IsFiniteMeasure (realLebesgue.restrict (Ico 0 L.val)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono Ico_subset_Icc_self).trans_lt
        (isCompact_Icc.measure_lt_top (μ := realLebesgue))).ne
  unfold circleLaw
  infer_instance

theorem singleLaw_finite (L : Length) : IsFiniteMeasure (singleLaw L) := by
  have := circleLaw_finite L
  unfold singleLaw
  infer_instance

theorem torusLaw_finite (n : ℕ) (L : Length) : IsFiniteMeasure (torusLaw n L) := by
  have := circleLaw_finite L
  unfold torusLaw
  infer_instance

theorem measurePreserving_insert (n : ℕ) (L : Length) :
    MeasurePreserving (fun z : Configuration n L × Torus L => insert z.1 z.2)
      ((torusLaw n L).prod (singleLaw L)) (torusLaw (n + 1) L) := by
  have := singleLaw_finite L
  have := torusLaw_finite n L
  have h := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => singleLaw L) 0).symm
  have hs : MeasurePreserving Prod.swap
      ((torusLaw n L).prod (singleLaw L))
      ((singleLaw L).prod (torusLaw n L)) := Measure.measurePreserving_swap
  simpa [torusLaw, singleLaw, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Fin.insertNth_zero, Normal.insert, Function.comp_def] using h.comp hs

theorem measurableSet_shell (L : Length) (a : ℝ) (x : Torus L) :
    MeasurableSet {y | 2 * a < torusDistance L y x ∧ torusDistance L y x < 3 * a} := by
  have hd : Continuous (fun y : Torus L => torusDistance L y x) := by
    unfold torusDistance
    fun_prop
  exact ((isOpen_lt continuous_const hd).inter (isOpen_lt hd continuous_const)).measurableSet

theorem shellIndicator_integrable (L : Length) (a : ℝ) (x : Torus L) :
    Integrable (fun y => if 2 * a < torusDistance L y x ∧ torusDistance L y x < 3 * a
      then (1 : ℝ) else 0) (singleLaw L) := by
  have := singleLaw_finite L
  apply ((integrable_const (μ := singleLaw L) (1 : ℝ)).indicator
    (measurableSet_shell L a x)).congr
  filter_upwards [] with y
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

theorem shellIndicator_integral_le (hshell : ShellVolumeStatement)
    (L : Length) (a : ℝ) (ha : 0 < a) (x : Torus L) :
    (∫ y, (if 2 * a < torusDistance L y x ∧ torusDistance L y x < 3 * a
      then (1 : ℝ) else 0) ∂singleLaw L) ≤ (76 * Real.pi / 3) * a ^ 3 := by
  have he : (∫ y, (if 2 * a < torusDistance L y x ∧ torusDistance L y x < 3 * a
      then (1 : ℝ) else 0) ∂singleLaw L) =
      ((singleLaw L) {y | 2 * a < torusDistance L y x ∧ torusDistance L y x < 3 * a}).toReal := by
    simpa only [Set.indicator, mem_ofPred_eq, Pi.one_apply, measureReal_def] using
      (integral_indicator_one (μ := singleLaw L) (measurableSet_shell L a x))
  rw [he]
  calc
    _ ≤ (ENNReal.ofReal ((76 * Real.pi / 3) * a ^ 3)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hshell L a ha x)
    _ = (76 * Real.pi / 3) * a ^ 3 := ENNReal.toReal_ofReal (by positivity)

theorem rawGradient_bound_fibers (hraw : RawGradientBoundStatement)
    (n : ℕ) (L : Length) (a : ℝ) (ha : 0 < a) :
    ∀ᵐ X ∂torusLaw n L, ∀ᵐ y ∂singleLaw L,
      (∑ p, ‖rawGradient n L a p (insert X y)‖ ^ 2) ≤
        2 / (L.val ^ 3 * a ^ 2) *
          ∑ i : Fin n, if 2 * a < torusDistance L y (X i) ∧
            torusDistance L y (X i) < 3 * a then 1 else 0 := by
  have := singleLaw_finite L
  have h := (measurePreserving_insert n L).quasiMeasurePreserving.ae (hraw n L a ha)
  simpa only [Normal.insert, Fin.cons_zero, Fin.cons_succ] using Measure.ae_ae_of_ae_prod h

theorem rawGradient_energy_le (hshell : ShellVolumeStatement)
    (n : ℕ) (L : Length) (a : ℝ) (ha : 0 < a) (X : Configuration n L)
    (hLp : ∀ p : Direction (n + 1),
      MemLp (fun y => rawGradient n L a p (insert X y)) 2 (singleLaw L))
    (hbound : ∀ᵐ y ∂singleLaw L,
      (∑ p, ‖rawGradient n L a p (insert X y)‖ ^ 2) ≤
        2 / (L.val ^ 3 * a ^ 2) *
          ∑ i : Fin n, if 2 * a < torusDistance L y (X i) ∧
            torusDistance L y (X i) < 3 * a then 1 else 0) :
    (∑ p : Direction (n + 1),
      ∫ y, ‖rawGradient n L a p (insert X y)‖ ^ 2 ∂singleLaw L) ≤
        (152 * Real.pi / 3) * (n * a / L.val ^ 3) := by
  have hI (p : Direction (n + 1)) :
      Integrable (fun y => ‖rawGradient n L a p (insert X y)‖ ^ 2) (singleLaw L) :=
    (hLp p).norm.integrable_sq
  have hS (i : Fin n) := shellIndicator_integrable L a (X i)
  calc
    _ = ∫ y, ∑ p : Direction (n + 1),
        ‖rawGradient n L a p (insert X y)‖ ^ 2 ∂singleLaw L :=
      (integral_finsetSum _ (fun p _ => hI p)).symm
    _ ≤ ∫ y, 2 / (L.val ^ 3 * a ^ 2) *
        ∑ i : Fin n, (if 2 * a < torusDistance L y (X i) ∧
          torusDistance L y (X i) < 3 * a then (1 : ℝ) else 0) ∂singleLaw L :=
      integral_mono_ae (integrable_finsetSum _ (fun p _ => hI p))
        ((integrable_finsetSum _ (fun i _ => hS i)).const_mul _) hbound
    _ = 2 / (L.val ^ 3 * a ^ 2) * ∑ i : Fin n,
        ∫ y, (if 2 * a < torusDistance L y (X i) ∧
          torusDistance L y (X i) < 3 * a then (1 : ℝ) else 0) ∂singleLaw L := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hS i)]
    _ ≤ 2 / (L.val ^ 3 * a ^ 2) * ∑ _i : Fin n, (76 * Real.pi / 3) * a ^ 3 := by
      apply mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => shellIndicator_integral_le hshell L a ha (X i))
      exact div_nonneg (by norm_num)
        (mul_nonneg (pow_nonneg L.property.le _) (sq_nonneg a))
    _ = (152 * Real.pi / 3) * (n * a / L.val ^ 3) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ha.ne', L.property.ne']
      ring

theorem OrbitalEnergyAssemblyStatement_holds :
    SFLean.Full.Normal.OrbitalEnergyAssemblyStatement := by
  intro hmass hshell hraw hnormalized n L a ha hexclusion
  have hz : 0 < 1 - exclusion n L a := sub_pos.mpr hexclusion
  filter_upwards [rawGradient_bound_fibers hraw n L a ha,
    hnormalized n L a ha hexclusion] with X hrawX hnormalizedX
  have hmassX := (hmass n L a ha hexclusion X).2.1
  have hm : 0 < orbitalMass n L a X := hz.trans_le hmassX
  have hrawEnergy := rawGradient_energy_le hshell n L a ha X
    (fun p => (hnormalizedX.1 p).1) hrawX
  have hcontraction (p : Direction (n + 1)) :
      orbitalMass n L a X *
        (∫ y, ‖orbitalGradient n L a p (insert X y)‖ ^ 2 ∂singleLaw L) ≤
      ∫ y, ‖rawGradient n L a p (insert X y)‖ ^ 2 ∂singleLaw L := by
    simpa only [Real.sq_sqrt hm.le] using hnormalizedX.2.2 p
  have hnonneg : 0 ≤ orbitalEnergy n L a X :=
    Finset.sum_nonneg fun p _ => integral_nonneg fun y => sq_nonneg _
  have henergy : (1 - exclusion n L a) * orbitalEnergy n L a X ≤
      (152 * Real.pi / 3) * (n * a / L.val ^ 3) := by
    calc
      _ ≤ orbitalMass n L a X * orbitalEnergy n L a X :=
        mul_le_mul_of_nonneg_right hmassX hnonneg
      _ = ∑ p : Direction (n + 1), orbitalMass n L a X *
          (∫ y, ‖orbitalGradient n L a p (insert X y)‖ ^ 2 ∂singleLaw L) := by
        rw [orbitalEnergy, Finset.mul_sum]
      _ ≤ ∑ p : Direction (n + 1),
          ∫ y, ‖rawGradient n L a p (insert X y)‖ ^ 2 ∂singleLaw L :=
        Finset.sum_le_sum fun p _ => hcontraction p
      _ ≤ _ := hrawEnergy
  calc
    orbitalEnergy n L a X ≤
        ((152 * Real.pi / 3) * (n * a / L.val ^ 3)) / (1 - exclusion n L a) :=
      (le_div_iff₀ hz).mpr (by simpa only [mul_comm] using henergy)
    _ = gradientCost n L a := by
      unfold gradientCost
      field_simp [hz.ne', L.property.ne']

end SFLean.Full.W.NIX041
