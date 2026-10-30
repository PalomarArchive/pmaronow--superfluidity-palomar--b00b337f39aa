module

public import SFLean.W.F2LTO020.CodedMoves
public import SFLean.W.F2LTO020.PhysicalGain
public import SFLean.W.F2LTO020.SlabMoments

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO020
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem model_skel_probability (c : Choices) (hc : PreparedV2 c)
    (p : SlabParams) (hp : ScaledInput c p) (A : SurgeryAdapter p)
    (h : EncodingAgreementV2 c p A) : IsProbabilityMeasure (model A).skelLaw := by
  have hK : 20 ≤ p.K.val := by have hK := hp.1.2.2.1; omega
  have hR := hc.2.2 p.K.val hK
  haveI : IsProbabilityMeasure (SFLean.Full.Routes.windingLaw p.K.val) := hR.2.2.1
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hskel, _⟩
  rw [hskel]
  infer_instance

theorem physical_bad_null (hcycle : CyclicWindingStatement)
    (c : Choices) (p : SlabParams) (hp : standing p) (A : SurgeryAdapter p)
    (h : EncodingAgreementV2 c p A) [IsProbabilityMeasure (model A).skelLaw]
    (hconstruct : (model A).ConstructionLaws)
    (B : Set (Marked p)) (hB : MeasurableSet B)
    (hgood : ∀ z ∈ B, selected p z ∧
      (model A).exposed (A.stateEquiv z) = A.expEquiv (expose p z))
    (z : Marked p) (hz : z ∈ B) :
    physicalAccepted A h.1 z {z' | z' ∈ B ∧ ¬(1 : ℝ) ≤ phi p z' - phi p z} = 0 := by
  have hi := h.2.1
  have hφ : Measurable (phi p) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable.comp (measurable_slabWinding p)
  let C : Set (model A).X := {x | A.stateEquiv.symm x ∈ B ∧
    ¬(1 : ℝ) ≤ phi p (A.stateEquiv.symm x) - phi p z}
  have hC : MeasurableSet C := (hB.preimage hi).inter
    (measurableSet_le measurable_const ((hφ.comp hi).sub_const (phi p z))).compl
  have hbad : MeasurableSet {z' : Marked p | z' ∈ B ∧ ¬(1 : ℝ) ≤ phi p z' - phi p z} :=
    hB.inter (measurableSet_le measurable_const (hφ.sub_const (phi p z))).compl
  have hlocal (a : ℕ) (ha : a ∈ Finset.Icc 1 (model A).m) (Γ : (model A).Skel) :
      (model A).accepted a (Γ, A.stateEquiv z) C = 0 := by
    have hc := hconstruct.1 a ha
    by_cases he : (model A).exposed (A.stateEquiv z) ∈ (model A).good
    · let E := (model A).exposed (A.stateEquiv z)
      let y := (model A).decode (A.stateEquiv z)
      have hrec : (model A).embed E y = A.stateEquiv z := hconstruct.2.2 _
      have hf : Measurable (C.indicator (1 : (model A).X → ℝ≥0∞)) := measurable_const.indicator hC
      have ht := hc.2.2 E he Γ (C.indicator 1) hf y
      rw [hrec] at ht
      rw [← lintegral_indicator_one hC, ht]
      apply Finset.sum_eq_zero
      intro u _
      by_cases hrate : u.R (model A).router y.matching Γ = 0
      · simp only [SFLean.Surgery.Fiber.qAct, hrate, zero_mul]
      · have hsel : (model A).router.route (SFLean.Surgery.bad ((model A).rows E) a y.matching) Γ =
            some u.1.toRoute := by
          unfold SFLean.Surgery.LabeledRoute.R SFLean.Surgery.selRate at hrate
          split_ifs at hrate with hsel
          · exact hsel
          · exact False.elim (hrate rfl)
        have hzero : lmarginal (fun i => ((model A).fiber E).K i
            (SFLean.Surgery.ract y.matching u.perm i)) u.selected
            (fun paths => ((model A).fiber E).Φ u.selected paths *
              C.indicator 1 ((model A).embed E ⟨SFLean.Surgery.ract y.matching u.perm, paths⟩))
              y.paths = 0 := by
          unfold lmarginal
          apply lintegral_eq_zero_of_ae_eq_zero
          apply ae_of_all
          intro η
          let paths := Function.updateFinset y.paths u.selected η
          let x' := (model A).embed E ⟨SFLean.Surgery.ract y.matching u.perm, paths⟩
          change _ * C.indicator 1 x' = 0
          by_cases hx : x' ∈ C
          · have hz' := hgood (A.stateEquiv.symm x') hx.1
            have hunch : ∀ i ∉ u.selected, paths i = y.paths i := by
              intro i hi
              simp only [paths, Function.updateFinset, hi, ↓reduceDIte]
            have hg := coded_cycle_gain hcycle c p hp A h z (A.stateEquiv.symm x')
              (hgood z hz).1 hz'.1 (by simpa only [A.stateEquiv.apply_symm_apply] using hz'.2)
              E (hgood z hz).2 y a u paths Γ hrec
              (by simp only [x', A.stateEquiv.apply_symm_apply]) hunch hsel
            exact False.elim (hx.2 hg)
          · rw [Set.indicator_of_notMem hx, mul_zero]
        dsimp only [SFLean.Surgery.Fiber.qAct]
        rw [hzero]
        simp
    · rw [hc.2.1 (A.stateEquiv z) he Γ]
      simp
  have hgroup (a : ℕ) (ha : a ∈ Finset.Icc 1 (model A).m) :
      (model A).qGroup a (A.stateEquiv z) C = 0 := by
    rw [SFLean.SkeletonB.SurgeryModel.qGroup,
      SFLean.Variance.completion_glue_mixture_apply (model A).skelLaw
        ((model A).accepted a) (A.stateEquiv z) C hC]
    simp only [hlocal a ha, lintegral_zero]
  rw [physicalAccepted, Kernel.map_apply _ hi]
  change (((model A).averageAccepted (A.stateEquiv z)).map A.stateEquiv.symm)
    {z' | z' ∈ B ∧ ¬(1 : ℝ) ≤ phi p z' - phi p z} = 0
  rw [Measure.map_apply hi hbad]
  change (model A).averageAccepted (A.stateEquiv z) C = 0
  rw [hconstruct.2.1]
  simp only [Finset.sum_eq_zero (fun a ha => hgroup a ha), mul_zero]

theorem accepted_increment (hcycle : CyclicWindingStatement) (hprob : SlabProbabilityStatement)
    (c : Choices) (hc : PreparedV2 c) (p : SlabParams) (hp : ScaledInput c p)
    (A : SurgeryAdapter p) (h : EncodingAgreementV2 c p A)
    (hmove : MoveEstimates c p (liftedQ A)) (hconstruct : (model A).ConstructionLaws) :
    ∀ᵐ z ∂(markedSlab p) ⊗ₘ physicalAccepted A h.1,
      (1 : ℝ) ≤ phi p z.2 - phi p z.1 := by
  haveI : IsProbabilityMeasure (markedSlab p) := (hprob p hp.1).2.1
  haveI : IsProbabilityMeasure (model A).skelLaw := model_skel_probability c hc p hp A h
  have hφ : Measurable (phi p) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable.comp (measurable_slabWinding p)
  have hdict : ∀ᵐ z ∂markedSlab p,
      (model A).exposed (A.stateEquiv z) = A.expEquiv (expose p z) :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgood : ∀ᵐ z ∂markedSlab p, selected p z ∧
      (model A).exposed (A.stateEquiv z) = A.expEquiv (expose p z) :=
    (hprob p hp.1).2.2.and hdict
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  let B := Nᶜ
  have hBm : MeasurableSet B := hNm.compl
  have hBae : ∀ᵐ z ∂markedSlab p, z ∈ B := by
    simpa only [ae_iff, B, mem_compl_iff, not_not, setOf_mem_eq] using hN0
  have hBgood : ∀ z ∈ B, selected p z ∧
      (model A).exposed (A.stateEquiv z) = A.expEquiv (expose p z) := by
    intro z hz
    by_contra hn
    exact hz (hNsub hn)
  have hQ := liftedQ_eq_completion A h.1 h.2.1
  haveI : IsMarkovKernel (SFLean.Variance.completion (physicalAccepted A h.1)) := by
    rw [← hQ]
    exact hmove.1
  have hq := subprob_of_markov_completion (physicalAccepted A h.1)
  haveI : IsFiniteKernel (physicalAccepted A h.1) :=
    SFLean.Variance.finiteKernel_of_subprob _ hq
  have hfull : SFLean.Variance.completion (physicalAccepted A h.1) ∘ₘ markedSlab p ≪ markedSlab p := by
    rw [← hQ]
    exact hmove.2.2.1
  rw [(SFLean.Variance.kernel_basics_final.2 (markedSlab p) _ hq).2] at hfull
  have hqac : physicalAccepted A h.1 ∘ₘ markedSlab p ≪ markedSlab p :=
    (Measure.AbsolutelyContinuous.add_left_iff.mp hfull).1
  have houtB : ∀ᵐ z ∂markedSlab p, ∀ᵐ z' ∂physicalAccepted A h.1 z, z' ∈ B :=
    Measure.ae_ae_of_ae_bind (physicalAccepted A h.1).aemeasurable
      (hBae.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr hqac))
  apply (Measure.ae_compProd_iff (measurableSet_le measurable_const
    ((hφ.comp measurable_snd).sub (hφ.comp measurable_fst)))).mpr
  filter_upwards [hBae, houtB] with z hz hout
  have hn := physical_bad_null hcycle c p hp.1 A h hconstruct B hBm hBgood z hz
  have ha : ∀ᵐ z' ∂physicalAccepted A h.1 z,
      ¬(z' ∈ B ∧ ¬(1 : ℝ) ≤ phi p z' - phi p z) := by
    simpa only [ae_iff, not_not] using hn
  filter_upwards [hout, ha] with z' hz' hi
  by_contra hn
  exact hi ⟨hz', hn⟩

end SFLean.Full.W.F2LTO020
