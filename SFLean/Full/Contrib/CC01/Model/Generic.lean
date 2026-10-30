module

public import SFLean.Full.Contrib.CC01.Model.Parameters
public import SFLean.W.LTX074.CanonicalConstruction
public import SFLean.W.LNX052.MarkedGain
public import SFLean.W.LNX003.Slab
public import SFLean.W.LNX034.Marked
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical
namespace SFLean.Full.Contrib.CC01.Model
open SFLean.Full.NCRI

/-- Completion is Markov for any constructed surgery model with a nonempty group set. -/
theorem completed_markov (S : SFLean.SkeletonB.SurgeryModel) (hm : 1 ≤ S.m)
    (hc : S.ConstructionLaws) (hsk : IsProbabilityMeasure S.skelLaw) :
    IsMarkovKernel S.Q := by
  letI := hsk
  have hq : ∀ a ∈ Finset.Icc 1 S.m, SFLean.Variance.IsSubProbKernel (S.qGroup a) := by
    intro a ha
    have hb := (hc.1 a ha).1
    letI : IsFiniteKernel (S.accepted a) := ⟨⟨1, ENNReal.one_lt_top, hb⟩⟩
    exact (SFLean.Variance.completion_mixture_final S.skelLaw (S.accepted a) hb).1
  have hsub : SFLean.Variance.IsSubProbKernel S.averageAccepted := by
    intro x
    rw [hc.2.1]
    calc
      _ ≤ (S.m : ℝ≥0∞)⁻¹ * ∑ _a ∈ Finset.Icc 1 S.m, (1 : ℝ≥0∞) :=
        _root_.mul_le_mul_right (Finset.sum_le_sum fun a ha => hq a ha x) _
      _ = 1 := by
        have hm0 : (S.m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : S.m ≠ 0)
        simp [Nat.card_Icc, ENNReal.inv_mul_cancel hm0 (ENNReal.natCast_ne_top _)]
  exact SFLean.Variance.def_var_completion_final _ hsub

theorem accepted_mass (S : SFLean.SkeletonB.SurgeryModel)
    (hμ : IsProbabilityMeasure S.μ) (hq : IsMarkovKernel S.Q) :
    (S.μ.compProd S.averageAccepted) univ =
      ∫⁻ x, S.averageAccepted x univ ∂S.μ := by
  letI := hμ
  letI : IsMarkovKernel (SFLean.Variance.completion S.averageAccepted) := hq
  have hsub := SFLean.Full.W.LNX052.accepted_subprob_of_completion S.averageAccepted
  letI : IsFiniteKernel S.averageAccepted :=
    (SFLean.Variance.kernel_basics_final.2 S.μ S.averageAccepted hsub).1
  rw [Measure.compProd_apply MeasurableSet.univ]
  congr 1

theorem accepted_mass_le_one (S : SFLean.SkeletonB.SurgeryModel)
    (hμ : IsProbabilityMeasure S.μ) (hq : IsMarkovKernel S.Q) :
    (S.μ.compProd S.averageAccepted) univ ≤ 1 := by
  letI := hμ
  letI : IsMarkovKernel (SFLean.Variance.completion S.averageAccepted) := hq
  rw [accepted_mass S hμ hq]
  calc
    _ ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂S.μ := lintegral_mono
      (SFLean.Full.W.LNX052.accepted_subprob_of_completion S.averageAccepted)
    _ = 1 := by simp

theorem moves_mass {N : ℕ} (S : SFLean.SkeletonB.SurgeryModel)
    (project : S.X → ConfigurationPath N) (hp : Measurable project)
    (M : Measure (Move N))
    (heq : M.map (fun m => (source m, destination m)) =
      (S.μ.compProd S.averageAccepted).map (fun z => (project z.1, project z.2))) :
    M univ = (S.μ.compProd S.averageAccepted) univ := by
  have hleft := congrArg (fun ν => ν univ) heq
  have hfst : Measurable (fun m : Move N => (source m, destination m)) := measurable_fst
  rw [Measure.map_apply hfst MeasurableSet.univ] at hleft
  have hpair : Measurable (fun z : S.X × S.X => (project z.1, project z.2)) := by fun_prop
  rw [Measure.map_apply hpair MeasurableSet.univ] at hleft
  simpa only [preimage_univ] using hleft

theorem physical_moments (d : Context) (hd : d.ready)
    (S : SFLean.SkeletonB.SurgeryModel) (project : S.X → ConfigurationPath d.count)
    (hp : Measurable project)
    (hlaw : S.μ.map project = slabLaw d.container d.count (latticeLength d.scale)
      (d.alpha/d.D) d.temperature d.duration) :
    IsProbabilityMeasure S.μ ∧ MemLp (fun x => slabArea (project x)) 2 S.μ := by
  have hs := d.standing hd
  have hin := hd.2.2.2.2.2
  have hcfg := hin.2.2.2.2.2
  have hpos : 0 < d.alpha/d.D :=
    (SFLean.Full.W.LNX034.container_standing d.parameters hs hcfg).2.1
  have hn : 1 ≤ d.count := hin.1
  have hΩ := hd.2.1
  have ht := hin.2.2.2.2.1
  have hprob : IsProbabilityMeasure
      (slabLaw d.container d.count (latticeLength d.scale) (d.alpha/d.D)
        d.temperature d.duration) := by
    letI : IsProbabilityMeasure
        (law d.container d.count (latticeLength d.scale) (d.alpha/d.D) d.temperature) :=
      SFLean.Full.W.LNX034.canonical_probability d.parameters hs hcfg
    unfold slabLaw
    have hslice : Measurable (fun x : Sample d.count =>
        slicePath (beta d.temperature) d.duration x.2) :=
      (SFLean.Full.W.LNX003.measurable_slicePath _ _ _).comp measurable_snd
    exact (Measure.isProbabilityMeasure_map_iff hslice.aemeasurable).2 inferInstance
  have hm := SFLean.Full.W.LNX003.SlabL2Statement_holds d.container d.count
    (latticeLength d.scale) (d.alpha/d.D) d.temperature d.duration hΩ hn hpos hcfg ht
  have hmap : IsProbabilityMeasure (S.μ.map project) := hlaw.symm ▸ hprob
  refine ⟨Measure.isProbabilityMeasure_of_map hp.aemeasurable, ?_⟩
  apply (memLp_map_measure_iff (SFLean.Full.W.LNX003.measurable_slabArea d.count).aestronglyMeasurable
    hp.aemeasurable).mp
  rwa [hlaw]

end SFLean.Full.Contrib.CC01.Model
