module

public import SFLean.Full.Contrib.CC01.Model.Move.Integration
public import SFLean.Full.Contrib.CC01.Model.Move.Support

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Full.NCRI SFLean.Full.NCRI.Local Concrete

theorem move_projection_of_refresh_measurable
    (hroute : RouteCodingStatement Concrete.F) (hmeas : RefreshMeasurableStatement) :
    MoveProjectionStatement Concrete.F := by
  intro hLocal d hd
  let hs := d.standing hd
  let e := stateEquiv d.parameters hs
  let S := seed d hs e
  let T := SFLean.Full.Torus.canonicalModel S
  let μ : Measure (Concrete.Coordinates d.parameters) := S.μ
  let ν : Measure (SFLean.Full.Routes.AreaSeed d.H) := S.skelLaw
  let q (a : ℕ) : Kernel (SFLean.Full.Routes.AreaSeed d.H × Concrete.Coordinates d.parameters)
      (Concrete.Coordinates d.parameters) :=
    if a ∈ Finset.Icc 1 S.m then T.accepted a else 0
  have hT : model d (Concrete.F d) = T := by
    change SFLean.Full.Torus.canonicalModel (base d (bundle d).data) = T
    rw [bundle_ready d hd]
    rfl
  have hc : T.ConstructionLaws := hT ▸ (canonical_laws_of_route_coding hroute hLocal d hd).2
  letI : IsProbabilityMeasure (markedSlab d.parameters) :=
    SFLean.Full.W.LNX034.markedSlab_probability d.parameters hs hd.2.2.2.2.2.2.2.2.2.2
  letI : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  letI : IsProbabilityMeasure ν := SFLean.Full.W.RTW063.areaLaw_probability d.H
  letI (a : ℕ) : IsFiniteKernel (q a) := by
    dsimp only [q]
    split_ifs with ha
    · exact ⟨⟨1, ENNReal.one_lt_top, (hc.1 a ha).1⟩⟩
    · infer_instance
  letI (a : ℕ) : IsFiniteKernel (SFLean.Variance.mixture ν (q a)) := by
    unfold SFLean.Variance.mixture
    infer_instance
  have hgroup : 1 ≤ T.m := hs.2.2.2.2.2.2.2.2.2.1
  have hsk : IsProbabilityMeasure T.skelLaw :=
    (show IsProbabilityMeasure ν from inferInstance)
  have hQ : IsMarkovKernel T.Q := completed_markov T hgroup hc hsk
  letI : IsMarkovKernel (SFLean.Variance.completion T.averageAccepted) := hQ
  have hsub := SFLean.Full.W.LNX052.accepted_subprob_of_completion T.averageAccepted
  letI : IsFiniteKernel T.averageAccepted := ⟨⟨1, ENNReal.one_lt_top, hsub⟩⟩
  let pair : Concrete.Coordinates d.parameters × Concrete.Coordinates d.parameters →
      ConfigurationPath d.count × ConfigurationPath d.count :=
    fun z => (Concrete.project d e z.1, Concrete.project d e z.2)
  have hp : Measurable pair :=
    ((measurable_project d e).comp measurable_fst).prodMk
      ((measurable_project d e).comp measurable_snd)
  have havg (x) (B) : T.averageAccepted x B =
      (S.m : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.Icc 1 S.m,
        SFLean.Variance.mixture ν (q a) x B := by
    rw [hc.2.1]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    have ha' : a ∈ Finset.Icc 1 S.m := ha
    dsimp only [q]
    rw [if_pos ha']
    rfl
  have hout : (moveMeasure d hs e).map (fun m => (source m,destination m)) =
      (μ.compProd T.averageAccepted).map pair := by
    calc
      _ = (S.m : ℝ≥0∞)⁻¹ • ∑ a ∈ Finset.Icc 1 S.m,
          (((μ.prod ν).bind (refreshFamily d hs e a)).map Prod.fst) := by
        change ((S.m : ℝ≥0∞)⁻¹ • ∑ a ∈ Finset.Icc 1 S.m,
          (μ.prod ν).bind (refreshFamily d hs e a)).map Prod.fst = _
        rw [Measure.map_smul _ measurable_fst.aemeasurable,
          Measure.map_finset_sum measurable_fst.aemeasurable]
      _ = (S.m : ℝ≥0∞)⁻¹ • ∑ a ∈ Finset.Icc 1 S.m,
          (μ.compProd (SFLean.Variance.mixture ν (q a))).map pair := by
        congr 1
        apply Finset.sum_congr rfl
        intro a ha
        apply mixture_pair μ ν (q a) (refreshFamily d hs e a)
          (hmeas hLocal d hd a ha) Prod.fst measurable_fst pair hp
        intro z
        dsimp only [q]
        rw [if_pos ha]
        exact refreshFamily_pair d hs e hc a ha z
      _ = _ := (compProd_finsetAverage μ (Finset.Icc 1 S.m) (S.m : ℝ≥0∞)⁻¹
          (fun a => SFLean.Variance.mixture ν (q a)) T.averageAccepted havg pair hp).symm
  let Goal (B : Bundle d) : Prop :=
    B.data.moves.map (fun m => (source m,destination m)) =
      ((model d B.data).μ.compProd (model d B.data).averageAccepted).map
        (fun z => (B.data.project z.1,B.data.project z.2))
  change Goal (bundle d)
  have hout' : Goal (readyBundle d hd) := hout
  exact (congrArg Goal (bundle_ready d hd)).mpr hout'

end SFLean.Full.Contrib.CC01.Model.Move
