module

public import SFLean.W.SLW027.RelabelIntegral
public import SFLean.W.SLW027.EndpointSupport

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW027
open SFLean.Full.Defs.Paths SFLean.Full.Slabs
open ProbabilityTheory

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

theorem double_bind_apply {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (F : A × A → Measure B) (hF : Measurable F)
    (E : Set B) (hE : MeasurableSet E) :
    (μ.bind (fun Y => μ.bind (fun Z => F (Y,Z)))) E =
      ∫⁻ Y, ∫⁻ Z, F (Y,Z) E ∂μ ∂μ := by
  rw [Measure.bind_apply hE (measure_family_bind μ hF).aemeasurable]
  apply lintegral_congr
  intro Y
  exact Measure.bind_apply hE (hF.comp measurable_prodMk_left).aemeasurable

theorem slotRelabel_at (G : Gas N X) [SFinite G.spatial] (β δ : Duration)
    (Kδ Ks : Kernel (Config N X × Config N X) (SlabPath N X))
    [IsSFiniteKernel Kδ] [IsSFiniteKernel Ks]
    (hδ : ∀ c, Kδ c = G.bridge δ c.1 c.2)
    (hs : ∀ c, Ks c = G.bridge (complementDuration β δ) c.1 c.2)
    (hS : MeasurableSet G.survival)
    (hperm : ∀ π : Equiv.Perm (Fin N),
      MeasurePreserving (fun Y : Config N X => fun i => Y (π i))
        (cutMeasure G) (cutMeasure G))
    (hinv : ∀ (Y Z : Config N X) (π : Equiv.Perm (Fin N)),
      kernelMass G (complementDuration β δ) ((fun i => Y (π i)),Z) =
        kernelMass G (complementDuration β δ) (Y,Z))
    (hzero : ∀ Y Z, Y ∉ G.configurations ∨ Z ∉ G.configurations →
      (G.bridge δ Y Z).restrict G.survival = 0) :
    (oneSlabLaw G β δ).map pathFamily =
      (G.Z β)⁻¹ • G.spatial.bind (fun Y => G.spatial.bind (fun Z =>
        kernelMass G (complementDuration β δ) (Z,Y) • (G.bridge δ Y Z).restrict G.survival)) := by
  letI : SFinite (cutMeasure G) := by unfold cutMeasure; infer_instance
  let Rδ := rawKernel G Kδ hS
  let Rs := rawKernel G Ks hS
  let B := Kδ.restrict hS
  have hRδ : ∀ c, Rδ c = rawSlab G δ c := rawKernel_apply G δ Kδ hδ hS
  have hRs : ∀ c, Rs c = rawSlab G (complementDuration β δ) c :=
    rawKernel_apply G (complementDuration β δ) Ks hs hS
  have hB (c) : B c = (G.bridge δ c.1 c.2).restrict G.survival := by
    dsimp only [B]
    rw [Kernel.restrict_apply, hδ]
  letI : IsSFiniteKernel Rδ := rawKernel_sfinite G Kδ hS
  have hw : Measurable (kernelMass G (complementDuration β δ)) := by
    change Measurable (fun c => rawSlab G (complementDuration β δ) c univ)
    simpa only [hRs] using Rs.measurable_coe MeasurableSet.univ
  let F (c : Config N X × Config N X) :=
    kernelMass G (complementDuration β δ) (c.2,c.1) • (rawSlab G δ c).map (fun d => (c,d))
  have hF : Measurable F := by
    apply measure_family_smul (hw.comp measurable_swap)
    simpa only [hRδ, id_eq] using kernel_map_parameter Rδ id measurable_id
  let H (c : Config N X × Config N X) :=
    kernelMass G (complementDuration β δ) (c.2,c.1) • B c
  have hH : Measurable H := measure_family_smul (hw.comp measurable_swap) B.measurable
  have hpath : Measurable (pathFamily (N := N) (X := X)) := measurable_snd.comp measurable_snd
  calc
    _ = (G.Z β)⁻¹ • G.spatial.bind (fun Y => G.spatial.bind (fun Z => H (Y,Z))) := by
      unfold oneSlabLaw
      rw [Measure.map_smul _ hpath.aemeasurable]
      congr 1
      ext E hE
      rw [Measure.map_apply hpath hE, Measure.bind_apply (hE.preimage hpath) hF.aemeasurable,
        double_bind_apply G.spatial H hH E hE]
      calc
        _ = ∫⁻ c, kernelMass G (complementDuration β δ) (c.2,c.1) *
            rawSlab G δ c (Prod.snd ⁻¹' E) ∂(cutMeasure G).prod (cutMeasure G) := by
          apply lintegral_congr
          intro c
          rw [Measure.smul_apply, smul_eq_mul,
            Measure.map_apply measurable_prodMk_left (hE.preimage hpath)]
          rfl
        _ = ∫⁻ Y, ∫⁻ Z, H (Y,Z) E ∂cutMeasure G ∂cutMeasure G := by
          simp_rw [rawSlab_path_apply G δ _ _ E hE]
          simpa only [H, hB, Measure.smul_apply, smul_eq_mul] using
            slot_sum_integral (cutMeasure G) B (kernelMass G (complementDuration β δ)) hw
              hperm hinv E hE
        _ = ∫⁻ Y, ∫⁻ Z, H (Y,Z) E ∂G.spatial ∂G.spatial := by
          apply cut_integral_eq_spatial G (fun c => H c E)
          intro Y Z hbad
          simp only [H, hB, hzero Y Z hbad, smul_zero, Measure.coe_zero, Pi.zero_apply]
    _ = _ := by
      congr 1
      congr 1
      funext Y
      congr 1
      funext Z
      dsimp only [H]
      rw [hB]

theorem SlotRelabelPathLawStatement_holds : SFLean.Full.Slabs.SlotRelabelPathLawStatement := by
  constructor
  · intro N L a _ β δ _
    letI : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
    letI : SigmaFinite (configurationLebesgue N) := by unfold configurationLebesgue; infer_instance
    letI : SFinite (torusLebesgue N L) := by
      unfold torusLebesgue startLaw
      infer_instance
    letI : SFinite (torusGas N L a).spatial :=
      inferInstanceAs (SFinite (torusLebesgue N L))
    letI := torusKernel_sfinite N L δ
    letI := torusKernel_sfinite N L (complementDuration β δ)
    apply slotRelabel_at (torusGas N L a) β δ (torusKernel N L δ)
      (torusKernel N L (complementDuration β δ))
      (torusKernel_apply N L δ) (torusKernel_apply N L (complementDuration β δ))
      (survives_open N L a).measurableSet (torus_cut_permute L a)
    · exact fun Y Z π => kernelMass_first_permute _ _ (torus_killed_permute L a _) Y Z π
    · exact torus_survivingBridge_zero L a δ
  · intro N L a Ω x₀ hs β δ _
    letI : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
    letI : SigmaFinite (configurationLebesgue N) := by unfold configurationLebesgue; infer_instance
    letI : SFinite (containerGas N L a Ω x₀).spatial :=
      inferInstanceAs (SFinite (configurationLebesgue N))
    letI := euclideanKernel_sfinite N δ
    letI := euclideanKernel_sfinite N (complementDuration β δ)
    apply slotRelabel_at (containerGas N L a Ω x₀) β δ (euclideanKernel N δ)
      (euclideanKernel N (complementDuration β δ)) (fun _ => rfl) (fun _ => rfl)
      (containerSurvives_open N L a Ω hs.2.2.1).measurableSet
      (container_cut_permute L a Ω x₀ hs.2.2.1)
    · exact fun Y Z π => kernelMass_first_permute _ _
        (container_killed_permute L a Ω hs.2.2.1 _) Y Z π
    · exact container_survivingBridge_zero L a Ω x₀ δ

end SFLean.Full.W.SLW027
