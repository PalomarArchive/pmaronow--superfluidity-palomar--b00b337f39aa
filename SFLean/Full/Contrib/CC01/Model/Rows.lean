module

public import SFLean.Full.Contrib.CC01.Model.Leaves
public import SFLean.W.LNX049.RowNormalizer

@[expose] public section

set_option maxHeartbeats 800000

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model
open SFLean.Full.NCRI

/-- The zero-default dyadic area is jointly Borel in reference point and path. -/
theorem joint_area_measurable :
    Measurable (fun p : R3 × Path => SFLean.Full.Defs.Paths.singleArea p.1 p.2) := by
  have hm (m : ℕ) : Measurable (fun p : R3 × Path =>
      SFLean.Full.Defs.Paths.singleLeftSum m p.1 p.2) := by
    apply Continuous.measurable
    unfold SFLean.Full.Defs.Paths.singleLeftSum SFLean.Full.Defs.Paths.cross3
    simp only [cross_apply]
    fun_prop
  have hs := measurableSet_exists_tendsto (l := (atTop : Filter ℕ)) hm
  apply measurable_of_tendsto_metrizable
    (f := fun (m : ℕ) (p : R3 × Path) => if ∃ v, Tendsto
      (fun n => SFLean.Full.Defs.Paths.singleLeftSum n p.1 p.2) atTop (𝓝 v)
      then SFLean.Full.Defs.Paths.singleLeftSum m p.1 p.2 else 0)
  · intro m
    exact Measurable.ite hs (hm m) measurable_const
  · apply tendsto_pi_nhds.mpr
    intro p
    by_cases hp : ∃ v, Tendsto
        (fun m => SFLean.Full.Defs.Paths.singleLeftSum m p.1 p.2) atTop (𝓝 v)
    · simpa only [SFLean.Full.Defs.Paths.singleArea, ite_eq_left hp] using
        Classical.epsilon_spec hp
    · simp only [SFLean.Full.Defs.Paths.singleArea, ite_eq_right hp]
      exact tendsto_const_nhds

theorem rowStart_measurable (N : ℕ) : Measurable (@rowStart N) := by
  have hlabel : Measurable (fun e : RowEnvironment N => routeLabel e.1 e.2) := by
    apply measurable_from_prod_countable_left
    intro k
    exact (measurable_pi_apply k).comp measurable_snd.snd.snd
  have hstart : Measurable (fun e : RowEnvironment N => source e.1 0) := by
    unfold source
    fun_prop
  have heval : Measurable (fun z : (Fin N → R3) × Fin N => z.1 z.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  exact heval.comp (hstart.prodMk hlabel)

theorem bridge_area_measurable :
    Measurable (fun p : R3 × Path => |bridgeArea p.1 p.2|) := by
  have hproj : Measurable (fun x : R3 => x (2 : Fin 3)) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).measurable
  have harea : Measurable (fun p : R3 × Path =>
      (SFLean.Full.Defs.Paths.singleArea p.1 p.2) (2 : Fin 3)) :=
    hproj.comp joint_area_measurable
  change Measurable (fun p : R3 × Path =>
    |(SFLean.Full.Defs.Paths.singleArea p.1 p.2) (2 : Fin 3)|)
  exact harea.abs

attribute [local irreducible] bridgeArea rowStart

theorem row_area_measurable (N : ℕ) :
    Measurable (fun p : RowEnvironment N × Path => |bridgeArea (rowStart p.1) p.2|) := by
  have hread : Measurable (fun p : RowEnvironment N × Path => (rowStart p.1,p.2)) :=
    ((rowStart_measurable N).comp measurable_fst).prodMk measurable_snd
  exact bridge_area_measurable.comp hread

theorem regular_rows (F : Family) (hRows : RowKernelStatement F)
    (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) (side : Bool) :
    rowRegular (if side then (F d).targetRows else (F d).sourceRows) side d.duration
      (lowerRowMass d.choices.t.val) := by
  obtain ⟨hfinite, hmarkov, hb⟩ := hRows hLocal d hd side
  refine ⟨hfinite, hmarkov, row_area_measurable _, ?_⟩
  filter_upwards [hb] with e he
  have hdom := he.2.1
  letI := SFLean.Full.W.LNX049.bridgeMeasure_finite d.duration (rowStart e) (rowEnd side e)
  have hfin : (if side then (F d).targetRows else (F d).sourceRows).raw e univ ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ _) (Measure.le_iff'.1 hdom univ)
  exact ⟨he.1, hdom, hfin, he.2.2.1, he.2.2.2⟩

end SFLean.Full.Contrib.CC01.Model
