module

public import SFLean.Full.Slabs.Concatenation
public import OAI.Analysis.HardSphere.Kernels.FiniteKernelPi

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW010
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
  [T2Space X] [SecondCountableTopology X] [BorelSpace X]

def SlabEndpoints (c : Config N X × Config N X) (d : Slab N X) : Prop :=
  d.2 zeroTime = c.1 ∧ d.2 oneTime = fun i => c.2 (d.1.val i)

theorem measurableSet_slabEndpoints (c : Config N X × Config N X) :
    MeasurableSet {d : Slab N X | SlabEndpoints c d} := by
  apply MeasurableSet.inter
  · exact measurableSet_eq_fun ((ContinuousMap.measurable_eval zeroTime).comp measurable_snd)
      measurable_const
  · exact measurableSet_eq_fun ((ContinuousMap.measurable_eval oneTime).comp measurable_snd)
      ((measurable_of_countable (fun π : PermCode N => fun i => c.2 (π.val i))).comp measurable_fst)

theorem measurableSet_compatible (β δ : Duration) :
    MeasurableSet {w : Decomposed N X β δ | Compatible β δ w} := by
  let : BorelSpace (Pieces N X β δ) := Pi.borelSpace
  apply IsClosed.measurableSet
  simp only [Compatible, ofPred_forall]
  apply isClosed_iInter
  intro j
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · apply isClosed_eq (by fun_prop)
    apply continuous_pi
    intro i
    have heval : Continuous (fun z : (Fin N → X) × Fin N => z.1 z.2) :=
      continuous_prod_of_discrete_right.2 fun k => continuous_apply k
    exact heval.comp
      ((by fun_prop : Continuous (fun w : Decomposed N X β δ => w.1 (nextIndex j))).prodMk
        ((continuous_apply i).comp (continuous_subtype_val.comp
          (continuous_fst.comp ((continuous_apply j).comp continuous_snd)))))

theorem rawSlab_endpoints (G : Gas N X) (s : Duration)
    (he : ∀ Y Z, ∀ᵐ x ∂G.bridge s Y Z, x zeroTime = Y ∧ x oneTime = Z)
    (c : Config N X × Config N X) : ∀ᵐ d ∂rawSlab G s c, SlabEndpoints c d := by
  unfold rawSlab
  apply Measure.ae_smul_measure
  apply Measure.ae_sum_iff.2
  intro π
  apply (ae_map_iff (measurable_const.prodMk measurable_id).aemeasurable
    (measurableSet_slabEndpoints c)).2
  exact ae_restrict_of_ae (he c.1 (fun i => c.2 (π i)))

omit [T2Space X] [SecondCountableTopology X] [BorelSpace X] in
theorem rawSlab_uniform_bound (G : Gas N X) (s : Duration)
    (hb : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ Y Z, G.bridge s Y Z univ ≤ C) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ c, rawSlab G s c univ ≤ C := by
  classical
  obtain ⟨C, hC, hb⟩ := hb
  refine ⟨(N.factorial : ℝ≥0∞)⁻¹ * ∑ _ : Equiv.Perm (Fin N), C, ?_, ?_⟩
  · exact ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (by exact_mod_cast Nat.factorial_pos N))
      (ENNReal.sum_lt_top.mpr fun _ _ => hC)
  · intro c
    simp only [rawSlab, Measure.smul_apply, smul_eq_mul,
      Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    refine mul_le_mul_right ?_ _
    apply Finset.sum_le_sum
    intro π _
    have hpair : Measurable (fun x : SlabPath N X => (⟨π, π.bijective⟩, x) :
        SlabPath N X → Slab N X) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply hpair MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans (hb _ _)

omit [T2Space X] [SecondCountableTopology X] [BorelSpace X] in
theorem measurable_rawSlab (G : Gas N X) (s : Duration) (hs : MeasurableSet G.survival)
    (hm : Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2)) :
    Measurable (rawSlab G s) := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [rawSlab, Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hE]
  apply Measurable.const_mul
  apply Measurable.tsum
  intro π
  have hpair : Measurable (fun x : SlabPath N X => (⟨π, π.bijective⟩, x) :
      SlabPath N X → Slab N X) := measurable_const.prodMk measurable_id
  simp only [Measure.map_apply hpair hE, Measure.restrict_apply (hpair hE)]
  have hf : Measurable (fun c : Config N X × Config N X =>
      (c.1, fun i => c.2 (π i))) := by fun_prop
  exact (Measure.measurable_coe ((hpair hE).inter hs)).comp (hm.comp hf)

theorem endpoint_support (G : Gas N X) (β δ : Duration)
    (he : ∀ (s : Duration) Y Z, ∀ᵐ x ∂G.bridge s Y Z,
      x zeroTime = Y ∧ x oneTime = Z)
    (hm : ∀ s : Duration, Measurable (rawSlab G s))
    (hb : ∀ s : Duration, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ c, rawSlab G s c univ ≤ C) :
    ∀ᵐ w ∂decomposedLaw G β δ, Compatible β δ w := by
  let κ (j : Fin (slabCount β δ)) : Kernel (Cuts N X β δ) (Slab N X) :=
    ⟨fun c => rawSlab G (slabDuration β δ j) (adjacentCuts β δ j c),
      (hm _).comp (by unfold adjacentCuts; fun_prop)⟩
  let : ∀ j, IsFiniteKernel (κ j) := fun j => by
    obtain ⟨C, hC, hb⟩ := hb (slabDuration β δ j)
    exact ⟨C, hC, fun c => hb _⟩
  let η := OAI.HardSphere.Comparison.finiteKernelPi κ
  have hη (c) : η c = rawProduct G β δ c :=
    OAI.HardSphere.Comparison.finiteKernelPi_apply κ c
  have hfinite (j : Fin (slabCount β δ)) (c : Cuts N X β δ) :
      IsFiniteMeasure (rawSlab G (slabDuration β δ j) (adjacentCuts β δ j c)) := by
    change IsFiniteMeasure (κ j c)
    infer_instance
  have hfamily : Measurable (fun c : Cuts N X β δ =>
      (rawProduct G β δ c).map (fun p => (c, p))) := by
    have heq : (fun c : Cuts N X β δ => (rawProduct G β δ c).map (fun p => (c,p))) =
        fun c => (Kernel.id.prod η) c := by
      funext c
      rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, hη]
    rw [heq]
    exact (Kernel.id.prod η).measurable
  unfold decomposedLaw
  apply Measure.ae_smul_measure
  rw [ae_iff, Measure.bind_apply
    (show MeasurableSet {w : Decomposed N X β δ | ¬Compatible β δ w} from
      (measurableSet_compatible β δ).compl) hfamily.aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all
  intro c
  change ((rawProduct G β δ c).map (fun p => (c,p))) {w | ¬Compatible β δ w} = 0
  rw [← ae_iff]
  apply (ae_map_iff (measurable_const.prodMk measurable_id).aemeasurable
    (measurableSet_compatible β δ)).2
  let : ∀ j : Fin (slabCount β δ),
      IsFiniteMeasure (rawSlab G (slabDuration β δ j) (adjacentCuts β δ j c)) := fun j => hfinite j c
  change ∀ᵐ p ∂Measure.pi (fun j => rawSlab G (slabDuration β δ j) (adjacentCuts β δ j c)),
    ∀ j, SlabEndpoints (adjacentCuts β δ j c) (p j)
  apply ae_all_iff.2
  intro j
  exact Measure.tendsto_eval_ae_ae.eventually
    (rawSlab_endpoints G (slabDuration β δ j) (he _) (adjacentCuts β δ j c))

end SFLean.Full.W.SLW010
