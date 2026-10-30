module

public import SFLean.W.LNX044.HalfEvents
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX044

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem measurable_frozenPath (p : Parameters) (k : Row p) : Measurable (frozenPath p · k) := by
  have h : Measurable (Sum.elim (fun _ : Unit => ContinuousMap.const Time (0 : R3))
      (Prod.snd : Row p × Path → Path)) := measurable_const.sumElim measurable_snd
  have heq (E : Exposed p) : frozenPath p E k =
      Sum.elim (fun _ : Unit => ContinuousMap.const Time (0 : R3)) Prod.snd (E.2.2.2 k) := by
    unfold frozenPath
    cases E.2.2.2 k with
    | inl u => rfl
    | inr b => cases b; rfl
  simp_rw [heq]
  exact h.comp ((measurable_pi_apply k).comp (measurable_snd.snd.snd :
    Measurable (fun E : Exposed p => E.2.2.2)))

theorem frozen_clearance_measurable (p : Parameters) (A : Set Time) (hA : IsCompact A) :
    MeasurableSet {q : Exposed p × Path | ∀ k j w, q.1.2.2.2 k = Sum.inr (j,w) →
      ∀ s ∈ A, r p < dist (q.2 s) (w s)} := by
  have hm (k : Row p) : MeasurableSet {q : Exposed p × Path |
      q.1.2.2.2 k = Sum.inl () ∨ ∀ s ∈ A, r p < dist (q.2 s) (frozenPath p q.1 k s)} := by
    apply MeasurableSet.union
    · have hcoord : Measurable (fun q : Exposed p × Path => q.1.2.2.2 k) :=
        (measurable_pi_apply k).comp measurable_fst.snd.snd.snd
      exact hcoord (by simpa only [image_singleton] using
        (measurableSet_singleton ()).inl_image :
          MeasurableSet ({Sum.inl ()} : Set (Unit ⊕ (Row p × Path))))
    · change MeasurableSet {q : Exposed p × Path |
        ∀ s ∈ A, r p < dist (q.2 s) (frozenPath p q.1 k s)}
      have hc := (clearance_open A hA (r p)).measurableSet.preimage
        (show Measurable (fun q : Exposed p × Path => (q.2, frozenPath p q.1 k)) from
          (measurable_snd.prodMk ((measurable_frozenPath p k).comp measurable_fst)))
      simpa only [preimage_ofPred_eq] using hc
  have hh := MeasurableSet.iInter hm
  convert hh using 1
  ext q
  simp only [mem_iInter, mem_setOf_eq]
  constructor
  · intro h k
    cases he : q.1.2.2.2 k with
    | inl u => left; cases u; rfl
    | inr b => right; simpa only [frozenPath, he] using h k b.1 b.2 he
  · intro h k j w he
    rcases h k with hh | hh
    · rw [he] at hh; cases hh
    · simpa only [frozenPath, he] using hh

theorem minus_event_measurable (p : Parameters) (i : Row p) :
    MeasurableSet {q : Exposed p × Path | halfMinus p (q.1.1.1 i) (minusExtension q.2) ∧
      ∀ k j w, q.1.2.2.2 k = Sum.inr (j,w) → ∀ s : Time, s.val ≤ 1/2 →
        r p < dist (minusExtension q.2 s) (w s)} := by
  apply MeasurableSet.inter
  · change MeasurableSet {q : Exposed p × Path | halfMinus p (q.1.1.1 i) (minusExtension q.2)}
    exact (halfMinus_closed p).measurableSet.preimage
      (show Measurable (fun q : Exposed p × Path => (q.1.1.1 i, minusExtension q.2)) from
        (((measurable_pi_apply i).comp measurable_fst.fst.fst).prodMk
          (continuous_minusExtension.measurable.comp measurable_snd)))
  · exact (frozen_clearance_measurable p {s : Time | s.val ≤ 1/2}
      ((isClosed_le continuous_subtype_val continuous_const).isCompact)).preimage
        (measurable_fst.prodMk (continuous_minusExtension.measurable.comp measurable_snd))

theorem plus_event_measurable (p : Parameters) (j : Row p) :
    MeasurableSet {q : Exposed p × Path | halfPlus p (q.1.1.2 j) (plusExtension q.2) ∧
      ∀ k l w, q.1.2.2.2 k = Sum.inr (l,w) → ∀ s : Time, 1/2 ≤ s.val →
        r p < dist (plusExtension q.2 s) (w s)} := by
  apply MeasurableSet.inter
  · change MeasurableSet {q : Exposed p × Path | halfPlus p (q.1.1.2 j) (plusExtension q.2)}
    exact (halfPlus_closed p).measurableSet.preimage
      (show Measurable (fun q : Exposed p × Path => (q.1.1.2 j, plusExtension q.2)) from
        (((measurable_pi_apply j).comp measurable_fst.fst.snd).prodMk
          (continuous_plusExtension.measurable.comp measurable_snd)))
  · exact (frozen_clearance_measurable p {s : Time | 1/2 ≤ s.val}
      ((isClosed_le continuous_const continuous_subtype_val).isCompact)).preimage
        (measurable_fst.prodMk (continuous_plusExtension.measurable.comp measurable_snd))

theorem singleBridge_probability (t : Duration) (x y : R3) :
    IsProbabilityMeasure (bridgeLaw t x y) := by
  let := (SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint 1 t (fun _ => x) (fun _ => y)).1
  unfold bridgeLaw SFLean.Full.Defs.Paths.singleBridge
  infer_instance

theorem measurable_bridgeLaw (t : Duration) :
    Measurable (fun q : R3 × R3 => bridgeLaw t q.1 q.2) := by
  have h := (Measure.measurable_map
    (fun z => SFLean.Full.Defs.Paths.containerParticlePath 1 z 0)
    (by
      apply Continuous.measurable
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun q : SFLean.Full.Defs.Paths.ContainerPath 1 × Time => q.1 q.2 0)
      fun_prop)).comp
      (SFLean.Full.W.PATH008.measurable_normalizedEuclideanBridge 1 t)
  exact h.comp (by fun_prop : Measurable (fun q : R3 × R3 =>
    ((fun _ : Fin 1 => q.1), (fun _ : Fin 1 => q.2))))

theorem measurable_pMinus (p : Parameters) (i : Row p) :
    Measurable (fun q : Exposed p × R3 => pMinus p q.1 i q.2) := by
  let κ : ProbabilityTheory.Kernel (Exposed p × R3) Path :=
    ⟨fun q => bridgeLaw p.t (q.1.1.1 i) q.2,
      by
        simpa only [Function.comp_def] using (measurable_bridgeLaw p.t).comp
          (show Measurable (fun q : Exposed p × R3 => (q.1.1.1 i,q.2)) from
            (((measurable_pi_apply i).comp measurable_fst.fst.fst).prodMk measurable_snd))⟩
  have hf (q) : IsFiniteMeasure (κ q) := by
    have := singleBridge_probability p.t (q.1.1.1 i) q.2
    exact inferInstance
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite
    ((minus_event_measurable p i).preimage (measurable_fst.fst.prodMk measurable_snd)) hf

theorem measurable_pPlus (p : Parameters) (j : Row p) :
    Measurable (fun q : Exposed p × R3 => pPlus p q.1 j q.2) := by
  let κ : ProbabilityTheory.Kernel (Exposed p × R3) Path :=
    ⟨fun q => bridgeLaw p.t q.2 (q.1.1.2 j),
      by
        simpa only [Function.comp_def] using (measurable_bridgeLaw p.t).comp
          (show Measurable (fun q : Exposed p × R3 => (q.2,q.1.1.2 j)) from
            (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst.fst.snd)))⟩
  have hf (q) : IsFiniteMeasure (κ q) := by
    have := singleBridge_probability p.t q.2 (q.1.1.2 j)
    exact inferInstance
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite
      ((plus_event_measurable p j).preimage (measurable_fst.fst.prodMk measurable_snd)) hf)
    measurable_const

theorem half_probabilities_le_one (p : Parameters) (E : Exposed p) (i j : Row p) (u : R3) :
    pMinus p E i u ≤ 1 ∧ pPlus p E j u ≤ 1 := by
  have hm := singleBridge_probability p.t (E.1.1 i) u
  have hp := singleBridge_probability p.t u (E.1.2 j)
  constructor
  · exact prob_le_one
  · unfold pPlus
    split
    · exact prob_le_one
    · exact zero_le

theorem measurable_anchor (p : Parameters) (i : Row p) : Measurable (anchor p · i) := by
  letI : Countable (LabelList p) := Function.Injective.countable (f := LabelList.entries) (by
    intro x y h
    cases x
    cases y
    cases h
    rfl)
  let F (L : Allocation p) : Cell :=
    if h : ∃ v : ActiveCell p, i ∈ (L v).entries then h.choose.val else fun _ => 0
  exact (measurable_of_countable F).comp
    (measurable_snd.snd.fst : Measurable (fun E : Exposed p => E.2.2.1))

theorem accessible_measurable (p : Parameters) (i j : Row p) :
    MeasurableSet {E : Exposed p | accessible p E i j} := by
  letI : SigmaFinite leb := by
    unfold leb SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  have hs : MeasurableSet {q : Exposed p × R3 |
      ENNReal.ofReal (9/10 : ℝ) ≤ pMinus p q.1 i q.2 * pPlus p q.1 j q.2} :=
    measurableSet_le measurable_const ((measurable_pMinus p i).mul (measurable_pPlus p j))
  have hm (w : Cell) : MeasurableSet {E : Exposed p | target (anchor p E i) w →
      ENNReal.ofReal (99/100 : ℝ) ≤ (leb.restrict (cell w))
        {u | ENNReal.ofReal (9/10 : ℝ) ≤ pMinus p E i u * pPlus p E j u}} := by
    have ht : MeasurableSet {E : Exposed p | target (anchor p E i) w} :=
      (to_countable {v : Cell | target v w}).measurableSet.preimage (measurable_anchor p i)
    have hm := measurableSet_le (measurable_const (a := ENNReal.ofReal (99/100 : ℝ)))
      (measurable_measure_prodMk_left (ν := leb.restrict (cell w)) hs)
    convert ht.compl.union hm using 1
    ext E
    simp only [mem_union, mem_compl_iff, mem_setOf_eq, mem_preimage, imp_iff_not_or, preimage_ofPred_eq]
  simpa only [accessible, ← ofPred_forall] using MeasurableSet.iInter hm

theorem HalfProbabilitiesStatement_holds :
    SFLean.Full.NCRI.Local.HalfProbabilitiesStatement := by
  intro p _
  exact ⟨half_probabilities_le_one p,
    fun i j => ⟨measurable_pMinus p i, measurable_pPlus p j⟩,
    accessible_measurable p⟩

end SFLean.Full.W.LNX044
