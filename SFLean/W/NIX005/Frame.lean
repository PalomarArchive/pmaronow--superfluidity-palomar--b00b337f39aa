module

public import SFLean.Full.Normal.FrameNodes
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Order.Lattice

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.NIX005
open SFLean.Full.Operators SFLean.Full.Normal

theorem circleLaw_finite (L : Length) : IsFiniteMeasure (circleLaw L) := by
  have h : realLebesgue (Ico 0 L.val) < ∞ := by
    unfold realLebesgue
    exact (measure_mono Ico_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have : IsFiniteMeasure (realLebesgue.restrict (Ico 0 L.val)) :=
    ⟨by simpa using h⟩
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

theorem orbital_fiber_continuous (n : ℕ) (L : Length) (a : ℝ)
    (X : Configuration n L) : Continuous (orbital n L a X) := by
  classical
  have hc (i : Fin n) : Continuous (fun y : Torus L => cutoff a (torusDistance L y (X i))) := by
    unfold cutoff torusDistance
    have hd : Continuous (fun y : Torus L =>
        Real.sqrt (∑ c : Fin 3, dist (y c) (X i c) ^ 2)) :=
      Real.continuous_sqrt.comp
        (continuous_finsetSum _ (fun c _ => ((continuous_apply c).dist continuous_const).pow 2))
    exact continuous_const.min
      ((continuous_const.max (hd.sub continuous_const)).div_const a)
  have hn : Continuous (nearestCutoff n L a X) := by
    unfold nearestCutoff
    by_cases h : n = 0
    · simp only [h, ite_true]
      exact continuous_const
    · simp only [h, ite_false]
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h)
      change Continuous (fun y => ⨅ i, cutoff a (torusDistance L y (X i)))
      simpa only [← Finset.inf'_univ_eq_ciInf] using
        Continuous.finset_inf'_apply Finset.univ_nonempty (fun i _ => hc i)
  exact (continuous_const.mul hn).div_const _

theorem insert_measurePreserving (n : ℕ) (L : Length) :
    MeasurePreserving (fun z : Configuration n L × Torus L => Normal.insert z.1 z.2)
      ((torusLaw n L).prod (singleLaw L)) (torusLaw (n + 1) L) := by
  have := singleLaw_finite L
  have := torusLaw_finite n L
  have h := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => singleLaw L) 0).symm
  have hs := Measure.measurePreserving_swap (μ := torusLaw n L) (ν := singleLaw L)
  convert h.comp hs using 1
  · funext z
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Normal.insert]
  · rfl

theorem asL2_norm_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℂ) (hf : MemLp f 2 μ) :
    ENNReal.ofReal (‖asL2 μ f‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
  rw [asL2, dite_eq_left hf, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, Lp.enorm_toLp]
  have he := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f)
    (p := (2 : NNReal)) (by norm_num) hf.aestronglyMeasurable
  simpa [ENNReal.rpow_natCast, ENNReal.ofReal_pow, ofReal_norm] using he

theorem orbital_mul_memLp (n : ℕ) (L : Length) (a : ℝ) (X : Configuration n L)
    (f : Torus L → ℂ) (hf : MemLp f 2 (singleLaw L)) :
    MemLp (fun y => (orbital n L a X y : ℂ) * f y) 2 (singleLaw L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  have hc := Complex.continuous_ofReal.comp (orbital_fiber_continuous n L a X)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  apply (hf.const_mul (C : ℂ)).mono (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with y
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right ((hC y (mem_univ y)).trans
    (by simpa using le_abs_self C)) (norm_nonneg _)

theorem insert_fibers_memLp (n : ℕ) (L : Length) (u : TorusL2 (n + 1) L) :
    ∀ᵐ X ∂torusLaw n L, MemLp (fun y => u (Normal.insert X y)) 2 (singleLaw L) := by
  have := singleLaw_finite L
  have := torusLaw_finite n L
  have hf := (Lp.memLp u).comp_measurePreserving (insert_measurePreserving n L)
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hi.prod_right_ae] with X hm hX
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hX

theorem coefficient_fourier_parseval (hfourier : FourierParsevalStatement)
    (n : ℕ) (L : Length) (a : ℝ) (u : TorusL2 (n + 1) L) (X : Configuration n L)
    (hX : MemLp (fun y => u (Normal.insert X y)) 2 (singleLaw L)) :
    (∑' p : Fin 3 → ℤ, ENNReal.ofReal (‖coefficient n L a p u X‖ ^ 2)) =
      ENNReal.ofReal (L.val ^ 3) * ∫⁻ y, ENNReal.ofReal
        (orbital n L a X y ^ 2 * ‖u (Normal.insert X y)‖ ^ 2) ∂singleLaw L := by
  have h := hfourier L _ (orbital_mul_memLp n L a X _ hX)
  simpa only [coefficient, mul_assoc, mul_left_comm, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

theorem FrameIdentityAssemblyStatement_holds :
    SFLean.Full.Normal.FrameIdentityAssemblyStatement := by
  intro _hspectrum hcoeff hparseval hfourier n hn L a ha he hne u
  have hc p := hcoeff n hn L a ha he hne u p
  have hp p :
      (∑' k, ENNReal.ofReal
        (‖inner ℂ (scalar (trialJet n L a k p)) (u : TorusL2 (n + 1) L)‖ ^ 2)) =
        ∫⁻ X, ENNReal.ofReal (‖coefficient n L a p (u : TorusL2 (n + 1) L) X‖ ^ 2)
          ∂torusLaw n L := by
    calc
      _ = ENNReal.ofReal
          (‖asL2 (torusLaw n L) (coefficient n L a p (u : TorusL2 (n + 1) L))‖ ^ 2) := by
        simp_rw [(hc p).2.2]
        exact hparseval n hn L a ha hne ⟨_, (hc p).2.1⟩
      _ = _ := asL2_norm_sq _ _ (hc p).1
  calc
    _ = ∑' p : Fin 3 → ℤ, ∑' k, ENNReal.ofReal
        (‖inner ℂ (scalar (trialJet n L a k p)) (u : TorusL2 (n + 1) L)‖ ^ 2) :=
      ENNReal.tsum_comm
    _ = ∑' p : Fin 3 → ℤ, ∫⁻ X, ENNReal.ofReal
        (‖coefficient n L a p (u : TorusL2 (n + 1) L) X‖ ^ 2) ∂torusLaw n L :=
      tsum_congr hp
    _ = ∫⁻ X, ∑' p : Fin 3 → ℤ, ENNReal.ofReal
        (‖coefficient n L a p (u : TorusL2 (n + 1) L) X‖ ^ 2) ∂torusLaw n L :=
      (lintegral_tsum (fun p =>
        ((hc p).1.aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal)).symm
    _ = ∫⁻ X, ENNReal.ofReal (L.val ^ 3) *
        ∫⁻ y, ENNReal.ofReal (orbital n L a X y ^ 2 *
          ‖(u : TorusL2 (n + 1) L) (Normal.insert X y)‖ ^ 2) ∂singleLaw L ∂torusLaw n L := by
      apply lintegral_congr_ae
      filter_upwards [insert_fibers_memLp n L (u : TorusL2 (n + 1) L)] with X hX
      exact coefficient_fourier_parseval hfourier n L a _ X hX
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end SFLean.Full.W.NIX005
