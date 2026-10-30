module

public import SFLean.W.ARW012.SumMoments

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace SFLean.Full.W.ARW012
open SFLean.Full.Defs.Paths SFLean.Full.Area

def vertexChord (m : ℕ) (v : Fin (2^m+1) → R3) (k : Fin (2^m)) : R3 :=
  v k.succ - v k.castSucc

lemma continuous_vertices (m : ℕ) : Continuous (dyadicVertices m) := by
  unfold dyadicVertices
  fun_prop

lemma continuous_residual (m : ℕ) : Continuous (midpointResidual m) := by
  unfold midpointResidual
  fun_prop

lemma continuous_crossSum (m : ℕ) : Continuous (crossSum m (vertexChord m)) := by
  unfold crossSum crossTerm cross3 vertexChord crossProduct
  fun_prop

lemma continuous_crossSum_coord (m : ℕ) (i : Fin 3) :
    Continuous (fun p => crossSum m (vertexChord m) p i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp (continuous_crossSum m)

lemma covariance_contraction (t : Duration) (d : R3) (m : ℕ) (i j : Fin 3) :
    (1/4 : ℝ) * (t.val / (2 * (2 : ℝ)^m)) *
      ∑ _k : Fin (2^m),
        ((∑ a : Fin 3, ((1/4 : ℝ)^m*d a*d a +
          2*t.val*((1/2 : ℝ)^m-(1/4 : ℝ)^m)*delta a a)) * delta i j -
          ((1/4 : ℝ)^m*d j*d i +
            2*t.val*((1/2 : ℝ)^m-(1/4 : ℝ)^m)*delta j i)) =
      bridgeIncrementCovariance t d m i j := by
  have hn : (2 : ℝ)^m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hnorm : (∑ a : Fin 3, d a*d a) = ‖d‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [pow_two]
  have hs : (∑ a : Fin 3, ((1/4 : ℝ)^m*d a*d a +
      2*t.val*((1/2 : ℝ)^m-(1/4 : ℝ)^m)*delta a a)) =
      (1/4 : ℝ)^m*‖d‖^2 + 3*(2*t.val*((1/2 : ℝ)^m-(1/4 : ℝ)^m)) := by
    simp only [delta, mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hnorm]
    simp
  rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have hd : delta j i = delta i j := by simp [delta, eq_comm]
  rw [hd]
  unfold bridgeIncrementCovariance
  field_simp
  ring

theorem BridgeIncrementMomentsStatement_holds : BridgeIncrementMomentsStatement := by
  intro hmid hid hch t X d m
  let μ := singleBridge t X (X+d)
  let ν := μ.map (dyadicVertices m)
  let J : Path → (Fin (2^m+1) → R3) × (Fin (2^m) → R3) :=
    fun x => (dyadicVertices m x, midpointResidual m x)
  have hμ : IsProbabilityMeasure μ := by
    dsimp [μ]
    unfold singleBridge normalizedEuclideanBridge independentNoise noiseLaw
    infer_instance
  let := hμ
  have hν : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let := hν
  let := midpoint_probability t m
  have hJ : Continuous J := (continuous_vertices m).prodMk (continuous_residual m)
  have hp : MeasurePreserving J μ (ν.prod (midpointNoiseLaw t m)) :=
    ⟨hJ.measurable, hmid t X (X+d) m⟩
  have hc (k : Fin (2^m)) (i : Fin 3) :
      MemLp (fun v => vertexChord m v k i) 2 ν := by
    change MemLp (fun v => vertexChord m v k i) 2 (μ.map (dyadicVertices m))
    rw [memLp_map_measure_iff (by unfold vertexChord; fun_prop)
      (continuous_vertices m).measurable.aemeasurable]
    exact ((hch t X d m k).1).eval_piLp i
  have hcv (k : Fin (2^m)) (i j : Fin 3) :
      (∫ v, vertexChord m v k i * vertexChord m v k j ∂ν) =
        (1/4 : ℝ)^m*d i*d j +
          2*t.val*((1/2 : ℝ)^m-(1/4 : ℝ)^m)*delta i j := by
    change (∫ v, vertexChord m v k i * vertexChord m v k j ∂μ.map (dyadicVertices m)) = _
    rw [integral_map (continuous_vertices m).measurable.aemeasurable
      (by unfold vertexChord; fun_prop)]
    exact (hch t X d m k).2 i j
  have heq (x : Path) : crossSum m (vertexChord m) (J x) = areaIncrement m X x := by
    exact (hid m X x).symm
  have hmem : MemLp (areaIncrement m X) 2 μ := by
    have h := (crossSum_memLp t m (vertexChord m) hc).comp_measurePreserving hp
    simpa only [Function.comp_def, heq] using h
  have hi := hmem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hsum := crossSum_memLp t m (vertexChord m) hc
  have hmean (i : Fin 3) : (∫ x, areaIncrement m X x i ∂μ) = 0 := by
    calc
      _ = ∫ p, crossSum m (vertexChord m) p i ∂ν.prod (midpointNoiseLaw t m) := by
        simp_rw [← heq]
        exact preserving_integral hp (fun p => crossSum m (vertexChord m) p i)
          ((hsum.eval_piLp i).integrable (by norm_num))
      _ = 0 := by
        rw [← eval_integral_piLp (fun j => (hsum.integrable (by norm_num)).eval_piLp j),
          crossSum_mean t m (vertexChord m) hc]
        rfl
  refine ⟨hmem, ?_, ?_⟩
  · ext i
    rw [eval_integral_piLp (fun j => hi.eval_piLp j), hmean]
    rfl
  · intro i j
    calc
      _ = ∫ p, crossSum m (vertexChord m) p i * crossSum m (vertexChord m) p j
          ∂ν.prod (midpointNoiseLaw t m) := by
        simp_rw [← heq]
        exact preserving_integral hp
          (fun p => crossSum m (vertexChord m) p i * crossSum m (vertexChord m) p j)
          ((hsum.eval_piLp i).integrable_mul (hsum.eval_piLp j))
      _ = _ := by
        rw [crossSum_second t m (vertexChord m) hc]
        simp_rw [hcv]
        exact covariance_contraction t d m i j

end SFLean.Full.W.ARW012
