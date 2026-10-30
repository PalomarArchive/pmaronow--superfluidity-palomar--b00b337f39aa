module

public import SFLean.Full.Cycles.Adapter
public import SFLean.Full.Cycles.Assembly

@[expose] public section

/-! Concrete realization of every cycle-related L4 import, including V2. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Cycles
open SFLean.Full.Defs.Paths

def L4CycleImportsStatement (response : ℕ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  SFLean.Normal.DomainMonoStatement (gas response) ∧
  SFLean.Normal.Lemma42Statement (gas response) ∧
  SFLean.Normal.Lemma43iStatement (gas response) ∧
  SFLean.Normal.Lemma43iiStatement (gas response) ∧
  SFLean.Normal.CycleCountMeasurableStatement (gas response)

theorem heat_compatible (L : Length) (t : Duration) (k : Z3) :
    heatDensity t (L.val • integerVector k) =
      SFLean.Normal.heat t.val (L.val ^ 2 * SFLean.Normal.zsq k) := by
  have hn : ‖L.val • integerVector k‖ ^ 2 = L.val ^ 2 * SFLean.Normal.zsq k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos L.property, mul_pow,
      EuclideanSpace.real_norm_sq_eq]
    rfl
  unfold heatDensity SFLean.Normal.heat
  rw [hn]
  congr 2 <;> ring

theorem sectors_adapter (response : ℕ → ℝ → ℝ → ℝ → ℝ) (h : LoopSectorsStatement) :
    SFLean.Normal.Lemma43iStatement (gas response) := by
  intro m L β hm hL hβ
  have hmpos : 0 < m := by omega
  let l := lengthOfReal L
  let t := multipleDuration m hmpos (durationOfReal β)
  refine ⟨(h l t).1, ?_⟩
  intro k
  change (if hm : 0 < m then loopBridge l (multipleDuration m hm (durationOfReal β)) else 0)
    {γ | integerLoopWinding l γ = k} = _
  rw [dif_pos hmpos, (h l t).2 k, heat_compatible]
  simp only [l, t, multipleDuration, lengthOfReal_pos L hL, durationOfReal_pos β hβ]

theorem integer_winding_measurable (hd : LiftDisplacementMeasurableStatement)
    (N : ℕ) (L : Length) : Measurable (integerWinding N L) := by
  apply integerPart_measurable.comp
  have hp (i : Fin N) : Continuous (fun s : Sample N L => particlePath N L s.2 i) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Sample N L × Time => p.1.2 p.2 i)
    fun_prop
  exact (measurable_const : Measurable (fun _ : Sample N L => L.val⁻¹)).smul
    (Finset.measurable_sum _ (fun i _ => (hd L).comp (hp i).measurable))

theorem cycle_integer_sum_measurable (hc : JoinContinuityStatement)
    (hd : LiftDisplacementMeasurableStatement) (N : ℕ) (L : Length) :
    Measurable (fun s : Sample N L =>
      ((cycles N L s).map (fun c => integerLoopWinding L c.2)).sum) := by
  simp only [cycles, Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum]
  apply measurable_from_prod_countable_right
  intro p
  change Measurable (fun x : ConfigurationPath N L => ∑ i ∈ roots (permutation p),
    integerLoopWinding L (cycleLoop L (permutation p) i x))
  exact Finset.measurable_sum _ (fun i _ =>
    (integer_loop_measurable hd L).comp (cycle_loop_measurable hc L (permutation p) i))

theorem winding_adapter (response : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hc : JoinContinuityStatement) (hd : LiftDisplacementMeasurableStatement)
    (hw : CycleWindingStatement) : SFLean.Normal.Lemma43iiStatement (gas response) := by
  intro N L a β hstd
  let l := lengthOfReal L
  have hm := measurableSet_eq_fun
    ((integer_winding_measurable hd N l).comp (decode_measurable N l))
    ((cycle_integer_sum_measurable hc hd N l).comp (decode_measurable N l))
  apply (ae_map_iff (embed_measurable N l).aemeasurable hm).mpr
  simpa only [Function.comp_apply, decode_embed] using
    ((hw N l a (durationOfReal β) ⟨hstd.1, hstd.2.2.1, hstd.2.2.2.2⟩).mono
      (fun _ h => h.2.2))

theorem coefficient_compatible (m : ℕ) (hm : 0 < m) (p q : ℝ≥0∞)
    (hp : p ≠ ⊤) (hq : q ≠ 0) (hqfinite : q ≠ ⊤) :
    ENNReal.ofReal (p.toReal / ((m : ℝ) * q.toReal)) = p / ((m : ℝ≥0∞) * q) := by
  have hreal : 0 < (m : ℝ) * q.toReal :=
    mul_pos (by exact_mod_cast hm) (ENNReal.toReal_pos hq hqfinite)
  have hd : (m : ℝ≥0∞) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hm.ne') hq
  have hf := ENNReal.div_ne_top hp hd
  simpa only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    (ENNReal.ofReal_toReal hf)

theorem smaller_partition_finite (response : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hreg : PartitionRegularityStatement) (hzero : ZeroParticlePartitionStatement)
    (N m : ℕ) (L a β : ℝ) (hstd : SFLean.Normal.Std (gas response) N L a β) :
    partition (N - m) (lengthOfReal L) a (durationOfReal β) ≠ ⊤ := by
  by_cases hz : N - m = 0
  · rw [hz, hzero]
    exact ENNReal.one_ne_top
  · apply (hreg (N - m) (lengthOfReal L) a (durationOfReal β) _).2
    exact ⟨by omega, hstd.2.2.1,
      domain_mono response N (N - m) L a (Nat.sub_le _ _) hstd.2.2.2.2⟩

theorem deletion_adapter (response : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hc : JoinContinuityStatement) (hreg : PartitionRegularityStatement)
    (hzero : ZeroParticlePartitionStatement) (hdelete : CycleDeletionStatement) :
    SFLean.Normal.Lemma42Statement (gas response) := by
  intro N L a β hstd F hF
  let l := lengthOfReal L
  let b := durationOfReal β
  change (∀ _m : ℕ, Loop l → ℝ≥0∞) at F
  change (∀ m, Measurable (F m)) at hF
  have hn : Std N l a := ⟨hstd.1, hstd.2.2.1, hstd.2.2.2.2⟩
  have hm := (cycle_test_measurable hc N l F hF).comp (decode_measurable N l)
  change (∫⁻ s, cycleSum N l F (decode N l s) ∂(bose N l a b).map (embed N l)) ≤
    ∑ m ∈ Finset.Icc 1 N,
      ENNReal.ofReal ((partition (N - m) l a b).toReal /
        ((m : ℝ) * (partition N l a b).toReal)) *
        ∫⁻ γ, F m γ ∂(if hm : 0 < m then loopBridge l (multipleDuration m hm b) else 0)
  have hmap : (∫⁻ s, cycleSum N l F (decode N l s) ∂(bose N l a b).map (embed N l)) =
      ∫⁻ s, cycleSum N l F s ∂bose N l a b := by
    simpa only [Function.comp_apply, decode_embed] using
      (lintegral_map (μ := bose N l a b) hm (embed_measurable N l))
  rw [hmap]
  refine ((hdelete N l a b hn).2.2 F hF).trans_eq ?_
  apply Finset.sum_congr rfl
  intro m hmem
  have hmp : 0 < m := by have := (Finset.mem_Icc.mp hmem).1; omega
  rw [← coefficient_compatible m hmp _ _ (smaller_partition_finite response hreg hzero N m L a β hstd)
    (hreg N l a b hn).1 (hreg N l a b hn).2]

theorem assemble_L4_cycles (response : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hc : JoinContinuityStatement) (hd : LiftDisplacementMeasurableStatement)
    (hreg : PartitionRegularityStatement) (hzero : ZeroParticlePartitionStatement)
    (h : CyclePackageStatement) : L4CycleImportsStatement response :=
  ⟨domain_mono response, deletion_adapter response hc hreg hzero h.1,
    sectors_adapter response h.2.1, winding_adapter response hc hd h.2.2.1,
    count_measurable_adapter response h.2.2.2⟩

end SFLean.Full.Cycles
