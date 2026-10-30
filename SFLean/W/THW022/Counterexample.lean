module

public import SFLean.Full.Thermal.Energy.Foundations

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.THW022

open SFLean.Full.Thermal.Energy

theorem nonzeroSector_vacuum (g : Geometry) (r : ℝ) : nonzeroSector g r 0 := by
  have hm : configLaw g 0 univ = 1 := Measure.pi_empty_univ _
  have hf : MemLp (fun _ : Config 0 => (1 : ℂ)) 2 (configLaw g 0) := by
    rw [MemLp, eLpNorm_const' _ (by norm_num) (by norm_num), hm]
    simp
  have hd : ∀ p : Direction 0,
      MemLp (derivative 0 (fun _ => (1 : ℂ)) p) 2 (configLaw g 0) :=
    fun p => Fin.elim0 p.1
  refine ⟨(hf.toLp _, fun p => (hd p).toLp _), subset_closure ?_, ?_⟩
  · refine ⟨fun _ => 1, contDiff_const, ?_, ?_, ?_, ?_, hf, hd, rfl⟩
    · cases g <;> simp [periodic]
    · cases g
      · trivial
      · exact (Set.toFinite _).isCompact
    · intro X _
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · intro _ π X
      rfl
  · change ‖hf.toLp _‖ = 1
    rw [Lp.norm_toLp, eLpNorm_const' _ (by norm_num) (by norm_num), hm]
    simp

def zeroThermalData (g : Geometry) : ThermalData g where
  eigenjet := fun _ _ _ => 0

theorem zeroThermalData_vacuum_invalid (p : Parameters) (W : Point → ℝ) :
    ¬ gibbsValid p (zeroThermalData p.geometry) 0 W := by
  intro h
  have hn := h.2.1.2.2.1 0 (by simp [gibbs])
  simpa [gibbs, zeroThermalData] using hn.2

theorem zeroThermalData_not_GibbsStateStatement (p : Parameters) :
    ¬ GibbsStateStatement p (zeroThermalData p.geometry) := by
  intro h
  apply zeroThermalData_vacuum_invalid p (fun _ => 0)
  exact h 0 (nonzeroSector_vacuum p.geometry (radius p)) (fun _ => 0)
    ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩

def counterexampleParameters : Parameters where
  geometry := .torus ⟨100, by norm_num⟩
  N := 1
  alpha := 1
  T := 1

theorem counterexampleParameters_valid : parametersValid counterexampleParameters := by
  apply parametersValid_of_geometry
  · change (∃ K : ℕ, 100 ≤ K ∧ (100 : ℝ) = K) ∧ 0 < (100 : ℝ) ^ 3
    exact ⟨⟨100, le_rfl, by norm_num⟩, by norm_num⟩
  · norm_num [counterexampleParameters]
  · norm_num [counterexampleParameters]
  · norm_num [counterexampleParameters]

theorem GibbsStateStatement_counterexample :
    parametersValid counterexampleParameters ∧
      ¬ GibbsStateStatement counterexampleParameters
        (zeroThermalData counterexampleParameters.geometry) :=
  ⟨counterexampleParameters_valid,
    zeroThermalData_not_GibbsStateStatement counterexampleParameters⟩

end SFLean.Full.W.THW022
