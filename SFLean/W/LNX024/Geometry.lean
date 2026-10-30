module

public import SFLean.Full.NCRI.GeometryNodes
public import Mathlib.Topology.Instances.Int
public import Mathlib.Data.Set.Finite.Lattice
public import SFLean.W.LNX024.Cutoff

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff Topology

namespace SFLean.Full.W.LNX024

open SFLean.Full.NCRI

theorem ActiveFiniteStatement_holds : SFLean.Full.NCRI.ActiveFiniteStatement := by
  intro U hU depth
  obtain ⟨C, hC⟩ := hU.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge C
  have hfin : (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-(N : ℤ)) (N : ℤ))).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  apply hfin.subset
  intro v hv i hi
  have hc : |(v i : ℝ)| ≤ (N : ℝ) := by
    calc
      |(v i : ℝ)| = ‖center v i‖ := by simp [NCRI.center]
      _ ≤ ‖center v‖ := PiLp.norm_apply_le _ _
      _ ≤ C := hC _ hv.1
      _ ≤ N := hN
  obtain ⟨hl, hu⟩ := abs_le.mp hc
  constructor
  · exact_mod_cast hl
  · exact_mod_cast hu

theorem container_size_pos {Ω : Set R3} (hΩ : geometric Ω) :
    leb Ω ≠ ⊤ ∧ 0 < size Ω := by
  have : Measure.IsAddHaarMeasure leb := by
    unfold leb SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  have hf : leb Ω < ⊤ := hΩ.2.1.measure_lt_top
  have hp : 0 < leb Ω := hΩ.1.measure_pos leb hΩ.2.2
  exact ⟨hf.ne, ENNReal.toReal_pos hp.ne' hf.ne⟩

theorem bulk_cutoff_exists : SFLean.Full.NCRI.BulkCutoffStatement := by
  intro Ω hΩ
  have : Measure.IsAddHaarMeasure leb := by
    unfold leb SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  exact smooth_cutoff_mass leb hΩ.1 hΩ.2.1 hΩ.2.2

theorem cutoff_energy_nonneg {Ω : Set R3} {g : R3 → ℝ} (hg : bulkCutoff Ω g) :
    0 ≤ cutoffEnergy g := by
  apply div_nonneg
  · exact integral_nonneg fun x => sq_nonneg _
  · exact hg.2.2.2.2.2.2.1.le

theorem ShapeScaleStatement_holds : SFLean.Full.NCRI.ShapeScaleStatement := by
  intro Ω hΩ
  refine ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  have hne : (cutoffEnergies Ω).Nonempty := by
    obtain ⟨g, hg⟩ := bulk_cutoff_exists Ω hΩ
    exact ⟨cutoffEnergy g, g, hg, rfl⟩
  have hinf : 0 ≤ sInf (cutoffEnergies Ω) := by
    apply le_csInf hne
    rintro e ⟨g, hg, rfl⟩
    exact cutoff_energy_nonneg hg
  obtain ⟨e, he, hel⟩ := exists_lt_of_csInf_lt hne
    (show sInf (cutoffEnergies Ω) < sInf (cutoffEnergies Ω) + 1 by linarith)
  obtain ⟨g, hg, rfl⟩ := he
  refine ⟨g, hg, hel.le.trans ?_⟩
  have hsqrt : Real.sqrt (sInf (cutoffEnergies Ω) + 1) ≤ shapeScale Ω :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hsquare := Real.sq_sqrt (show 0 ≤ sInf (cutoffEnergies Ω) + 1 by linarith)
  nlinarith [Real.sqrt_nonneg (sInf (cutoffEnergies Ω) + 1)]

end SFLean.Full.W.LNX024
