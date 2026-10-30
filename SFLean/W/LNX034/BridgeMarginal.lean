module

public import SFLean.Full.NCRI.LocalNodes
public import SFLean.W.SLW041.ContainerKernel
public import SFLean.W.PATH005.Normalizer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX034
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

attribute [local irreducible] SFLean.Full.Defs.Paths.euclideanBridge

def prefixPath (N : ℕ) (s t : Duration) (x : ConfigurationPath N) : ConfigurationPath N :=
  (SFLean.Full.Defs.Paths.splitEuclidean N s t x).2.1

theorem prefixPath_continuous (N : ℕ) (s t : Duration) : Continuous (prefixPath N s t) :=
  continuous_fst.comp (continuous_snd.comp
    (SFLean.Full.W.PATH012.continuous_splitEuclidean N s t))

theorem killed_prefix_apply (p : Parameters) (hΩ : IsOpen p.Ω) (s t : Duration)
    (X Z : Fin p.N → R3) (A : Set (ConfigurationPath p.N)) (hA : MeasurableSet A) :
    (((SFLean.Full.Defs.Paths.euclideanBridge p.N
      (SFLean.Full.Defs.Paths.addDuration s t) X Z).restrict
      (SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω)).map
        (prefixPath p.N s t)) A =
      ∫⁻ Y, killedKernel p t Y Z *
        ((SFLean.Full.Defs.Paths.euclideanBridge p.N s X Y).restrict
          (SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω)) A
        ∂SFLean.Full.Defs.Paths.configurationLebesgue p.N := by
  let B := SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω
  have hB : MeasurableSet B :=
    (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2
      p.N (side p) (r p) p.Ω hΩ).2.measurableSet
  let E : Set (SFLean.Full.Defs.Paths.SplitSpace p.N) := univ ×ˢ ((A ∩ B) ×ˢ B)
  have hE : MeasurableSet E := MeasurableSet.univ.prod ((hA.inter hB).prod hB)
  have hpre : SFLean.Full.Defs.Paths.splitEuclidean p.N s t ⁻¹' E =
      prefixPath p.N s t ⁻¹' A ∩ B := by
    ext x
    have hs := SFLean.Full.W.SLW041.container_split_survives_iff
      p.N (side p) (r p) p.Ω s t x
    simp only [E, mem_preimage, mem_prod, mem_univ, true_and, mem_inter_iff,
      prefixPath]
    tauto
  have hl : Measurable (fun Y => SFLean.Full.Defs.Paths.euclideanBridge p.N s X Y) :=
    (SFLean.Full.W.PATH024.measurable_euclideanBridge p.N s).comp
    (measurable_const.prodMk measurable_id)
  have hr : Measurable (fun Y => SFLean.Full.Defs.Paths.euclideanBridge p.N t Y Z) :=
    (SFLean.Full.W.PATH024.measurable_euclideanBridge p.N t).comp
    (measurable_id.prodMk measurable_const)
  letI : ∀ Y, IsFiniteMeasure (SFLean.Full.Defs.Paths.euclideanBridge p.N s X Y) :=
    fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite p.N s X Y
  letI : ∀ Y, IsFiniteMeasure (SFLean.Full.Defs.Paths.euclideanBridge p.N t Y Z) :=
    fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite p.N t Y Z
  have hprod := SFLean.Full.W.PATH012.measurable_family_prod hl hr
    (fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite p.N s X Y)
    (fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite p.N t Y Z)
  have hatt := SFLean.Full.W.PATH012.measurable_family_attach hprod (fun _ => inferInstance)
  have he := congrArg (fun μ : Measure (SFLean.Full.Defs.Paths.SplitSpace p.N) => μ E)
    (SFLean.Full.W.PATH018.euclidean_split p.N s t X Z)
  change (Measure.map (SFLean.Full.Defs.Paths.splitEuclidean p.N s t) _) E =
    ((SFLean.Full.Defs.Paths.configurationLebesgue p.N).bind (fun Y =>
      ((SFLean.Full.Defs.Paths.euclideanBridge p.N s X Y).prod
        (SFLean.Full.Defs.Paths.euclideanBridge p.N t Y Z)).map (Prod.mk Y))) E at he
  rw [Measure.map_apply (SFLean.Full.W.PATH012.continuous_splitEuclidean p.N s t).measurable hE,
    hpre, Measure.bind_apply hE hatt.aemeasurable] at he
  rw [Measure.map_apply (prefixPath_continuous p.N s t).measurable hA,
    Measure.restrict_apply ((prefixPath_continuous p.N s t).measurable hA), he]
  apply lintegral_congr
  intro Y
  rw [Measure.map_apply measurable_prodMk_left hE]
  simp only [E, mk_preimage_prod_right_eq_if, mem_univ, if_true, Measure.prod_prod,
    Measure.restrict_apply hA, killedKernel, B, mul_comm]

abbrev configLeb (p : Parameters) := SFLean.Full.Defs.Paths.configurationLebesgue p.N

def slabBridge (p : Parameters) (s : Duration) (X Y : Fin p.N → R3) :
    Measure (ConfigurationPath p.N) :=
  (SFLean.Full.Defs.Paths.euclideanBridge p.N s X Y).restrict
    (SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω)

theorem slabBridge_measurable (p : Parameters) (hΩ : IsOpen p.Ω) (s : Duration) :
    Measurable (fun c : Cuts p => slabBridge p s c.1 c.2) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [slabBridge, Measure.restrict_apply hA]
  exact (Measure.measurable_coe (hA.inter
    (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2
      p.N (side p) (r p) p.Ω hΩ).2.measurableSet)).comp
      (SFLean.Full.W.PATH024.measurable_euclideanBridge p.N s)

theorem killedKernel_measurable (p : Parameters) (hΩ : IsOpen p.Ω) (s : Duration) :
    Measurable (fun c : Cuts p => killedKernel p s c.1 c.2) := by
  have hB := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2
    p.N (side p) (r p) p.Ω hΩ).2.measurableSet
  exact (Measure.measurable_coe hB).comp
    (SFLean.Full.W.PATH024.measurable_euclideanBridge p.N s)

theorem symmetricKernel_measurable (p : Parameters) (hΩ : IsOpen p.Ω) (s : Duration) :
    Measurable (fun c : Cuts p => symmetricKernel p s c.1 c.2) := by
  unfold symmetricKernel
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro π _
  exact (killedKernel_measurable p hΩ s).comp
    (show Measurable (fun c : Cuts p => (c.1, fun i => c.2 (π i))) by fun_prop)

def pathMixture (p : Parameters) (s t : Duration) : Measure (ConfigurationPath p.N) :=
  ((configLeb p).prod (configLeb p)).bind (fun c =>
    symmetricKernel p t c.2 c.1 • slabBridge p s c.1 c.2)

theorem pathMixture_apply (p : Parameters) (hΩ : IsOpen p.Ω) (s t : Duration)
    (A : Set (ConfigurationPath p.N)) (hA : MeasurableSet A) :
    pathMixture p s t A = ∫⁻ X, ∫⁻ Y,
      symmetricKernel p t Y X * slabBridge p s X Y A ∂configLeb p ∂configLeb p := by
  letI : SigmaFinite SFLean.Full.Defs.Paths.euclideanLebesgue := by
    unfold SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  letI : SigmaFinite (configLeb p) := by
    dsimp [configLeb, SFLean.Full.Defs.Paths.configurationLebesgue]
    infer_instance
  have hw : Measurable (fun c : Cuts p => symmetricKernel p t c.2 c.1) :=
    (symmetricKernel_measurable p hΩ t).comp measurable_swap
  have hm := slabBridge_measurable p hΩ s
  rw [pathMixture, Measure.bind_apply hA
    (SFLean.Full.W.PATH018.measurable_weighted_measure hw hm).aemeasurable]
  simp only [Measure.smul_apply, smul_eq_mul]
  exact lintegral_prod _ (hw.mul ((Measure.measurable_coe hA).comp hm)).aemeasurable

end SFLean.Full.W.LNX034
