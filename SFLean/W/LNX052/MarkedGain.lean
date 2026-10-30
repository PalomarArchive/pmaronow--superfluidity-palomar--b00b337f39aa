module

public import SFLean.Full.NCRI.MarkedData
public import SFLean.Proofs.Variance.Final
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.LNX052

open SFLean.Full.NCRI

theorem measurable_singleArea (x₀ : R3) :
    Measurable (SFLean.Full.Defs.Paths.singleArea x₀) := by
  classical
  have hm (m : ℕ) : Measurable (SFLean.Full.Defs.Paths.singleLeftSum m x₀) := by
    apply Continuous.measurable
    unfold SFLean.Full.Defs.Paths.singleLeftSum SFLean.Full.Defs.Paths.cross3
    simp only [cross_apply]
    fun_prop
  have hs := measurableSet_exists_tendsto (l := (atTop : Filter ℕ)) hm
  apply measurable_of_tendsto_metrizable
    (f := fun m x => if ∃ v, Tendsto
      (fun n => SFLean.Full.Defs.Paths.singleLeftSum n x₀ x) atTop (𝓝 v)
      then SFLean.Full.Defs.Paths.singleLeftSum m x₀ x else 0)
  · intro m
    exact Measurable.ite hs (hm m) measurable_const
  · apply tendsto_pi_nhds.mpr
    intro x
    by_cases hx : ∃ v, Tendsto
        (fun m => SFLean.Full.Defs.Paths.singleLeftSum m x₀ x) atTop (𝓝 v)
    · simpa only [SFLean.Full.Defs.Paths.singleArea, ite_eq_left hx] using
        Classical.epsilon_spec hx
    · simp only [SFLean.Full.Defs.Paths.singleArea, ite_eq_right hx]
      exact tendsto_const_nhds

theorem continuous_particle {N : ℕ} (i : Fin N) :
    Continuous (fun x : ConfigurationPath N => particle x i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ConfigurationPath N × Time => p.1 p.2 i)
  fun_prop

theorem measurable_slabArea (N : ℕ) : Measurable (slabArea (N := N)) := by
  apply Finset.measurable_sum
  intro i _
  exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).measurable.comp
    ((measurable_singleArea 0).comp (continuous_particle i).measurable)

theorem measurable_increment (N : ℕ) : Measurable (increment (N := N)) :=
  ((measurable_slabArea N).comp (measurable_snd.comp measurable_fst)).sub
    ((measurable_slabArea N).comp (measurable_fst.comp measurable_fst))

theorem accepted_le_completion {X : Type} [MeasurableSpace X]
    (q : Kernel X X) (x : X) : q x ≤ SFLean.Variance.completion q x := by
  change q x ≤ q x + (1 - q x univ) • Measure.dirac x
  exact Measure.le_iff.mpr (fun s _ => by rw [Measure.add_apply]; exact le_self_add)

theorem accepted_subprob_of_completion {X : Type} [MeasurableSpace X]
    (q : Kernel X X) [IsMarkovKernel (SFLean.Variance.completion q)] :
    SFLean.Variance.IsSubProbKernel q := by
  intro x
  exact (Measure.le_iff.mp (accepted_le_completion q x) univ MeasurableSet.univ).trans_eq
    (measure_univ : SFLean.Variance.completion q x univ = 1)

theorem accepted_image_ac {X : Type} [MeasurableSpace X]
    (μ : Measure X) (q : Kernel X X)
    (h : SFLean.Variance.completion q ∘ₘ μ ≪ μ) : q ∘ₘ μ ≪ μ := by
  have hle : q ∘ₘ μ ≤ SFLean.Variance.completion q ∘ₘ μ := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.bind_apply hs q.aemeasurable,
      Measure.bind_apply hs (SFLean.Variance.completion q).aemeasurable]
    exact lintegral_mono fun x => Measure.le_iff.mp (accepted_le_completion q x) s hs
  exact hle.absolutelyContinuous.trans h

theorem MarkedGainIdentityStatement_holds :
    SFLean.Full.NCRI.MarkedGainIdentityStatement := by
  intro N W Ω L r T δ H D Csharp hphysical _hinput hpart
  rcases hphysical with
    ⟨hμ, hQ, hp, _hlaw, hO, _hcuts, hmap, _hmass, _hsmall, _hvalid, _ha, _hl⟩
  let := hμ
  let : IsMarkovKernel (SFLean.Variance.completion W.model.averageAccepted) := hQ
  have hsub : SFLean.Variance.IsSubProbKernel W.model.averageAccepted :=
    accepted_subprob_of_completion W.model.averageAccepted
  let : IsFiniteKernel W.model.averageAccepted :=
    (SFLean.Variance.kernel_basics_final.2 W.model.μ W.model.averageAccepted hsub).1
  have hgain := SFLean.Variance.completion_gain_final W.model.μ
    W.model.averageAccepted hsub
    (accepted_image_ac W.model.μ W.model.averageAccepted hpart.1)
    (markedObservable W) hO hpart.2.1
  let F : ConfigurationPath N × ConfigurationPath N → ℝ :=
    fun z => slabArea z.2 - slabArea z.1
  have hF : Measurable F :=
    ((measurable_slabArea N).comp measurable_snd).sub
      ((measurable_slabArea N).comp measurable_fst)
  have hproj : Measurable (fun z : W.model.X × W.model.X =>
      (W.project z.1, W.project z.2)) :=
    (hp.comp measurable_fst).prodMk (hp.comp measurable_snd)
  have hI : Integrable F
      ((W.model.μ.compProd W.model.averageAccepted).map
        (fun z => (W.project z.1, W.project z.2))) :=
    (integrable_map_measure hF.aestronglyMeasurable hproj.aemeasurable).2 hgain.1
  have hIM : Integrable F (W.moves.map (fun m => (source m, destination m))) := by
    rw [hmap]
    exact hI
  refine ⟨hIM.comp_measurable measurable_fst, ?_⟩
  calc
    markedGain W = ∫ z, F (W.project z.1, W.project z.2)
        ∂W.model.μ.compProd W.model.averageAccepted := hgain.2
    _ = ∫ z, F z ∂((W.model.μ.compProd W.model.averageAccepted).map
        (fun z => (W.project z.1, W.project z.2))) :=
      (integral_map hproj.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ z, F z ∂W.moves.map (fun m => (source m, destination m)) := by rw [hmap]
    _ = ∫ m, increment m ∂W.moves :=
      integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable

end SFLean.Full.W.LNX052
