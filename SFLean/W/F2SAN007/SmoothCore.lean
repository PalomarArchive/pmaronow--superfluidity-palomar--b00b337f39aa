module

public import SFLean.Full.Fix2.SAND.Dirichlet
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Topology ENNReal

namespace SFLean.Full.W.F2SAN007

open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {N C d : ℕ}
variable (B : ColorGeometry X N C) (R : FlatCharts X d)

omit [MeasurableSpace X] [MetricSpace X] in
theorem liftedDerivative_zero (p : Fin N × Fin d) :
    liftedDerivative R (0 : Configuration X N → ℂ) p = 0 := by
  funext x
  simp [liftedDerivative]

omit [MeasurableSpace X] [MetricSpace X] in
theorem liftedDerivative_add {f g : Configuration X N → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : Fin N → FlatSpace d => f (fun i => R.project (y i))))
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : Fin N → FlatSpace d => g (fun i => R.project (y i))))
    (p : Fin N × Fin d) :
    liftedDerivative R (f + g) p = liftedDerivative R f p + liftedDerivative R g p := by
  funext x
  simp only [liftedDerivative, Pi.add_apply]
  rw [fderiv_fun_add (hf.differentiable (by simp)).differentiableAt
    (hg.differentiable (by simp)).differentiableAt]
  rfl

omit [MeasurableSpace X] [MetricSpace X] in
theorem liftedDerivative_smul {f : Configuration X N → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : Fin N → FlatSpace d => f (fun i => R.project (y i))))
    (c : ℂ) (p : Fin N × Fin d) :
    liftedDerivative R (c • f) p = c • liftedDerivative R f p := by
  funext x
  simp only [liftedDerivative, Pi.smul_apply]
  rw [fderiv_fun_const_smul (hf.differentiable (by simp)).differentiableAt c]
  rfl

theorem smoothCoreAt_zero (S : Set (Configuration X N)) :
    (0 : PiLp 2 (fun _ : Option (Fin N × Fin d) => Lp ℂ 2 (B.law.restrict S))) ∈
      smoothCoreAt B R S := by
  have hd : ∀ p, MemLp (liftedDerivative R (0 : Configuration X N → ℂ) p) 2
      (B.law.restrict S) := by
    intro p
    rw [liftedDerivative_zero]
    exact MemLp.zero
  refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, MemLp.zero, hd, ?_⟩
  apply PiLp.ext
  intro p
  cases p <;> simp [liftedDerivative_zero]

theorem smoothCoreAt_add {S : Set (Configuration X N)}
    {u v : PiLp 2 (fun _ : Option (Fin N × Fin d) => Lp ℂ 2 (B.law.restrict S))}
    (hu : u ∈ smoothCoreAt B R S) (hv : v ∈ smoothCoreAt B R S) :
    u + v ∈ smoothCoreAt B R S := by
  rcases hu with ⟨f, hfs, hfc, hfa, hf, hdf, rfl⟩
  rcases hv with ⟨g, hgs, hgc, hga, hg, hdg, rfl⟩
  have hd : ∀ p, MemLp (liftedDerivative R (f + g) p) 2 (B.law.restrict S) := by
    intro p
    rw [liftedDerivative_add R hfs hgs]
    exact (hdf p).add (hdg p)
  refine ⟨f + g, hfs.add hgs, hfc.add hgc,
    (tsupport_add f g).trans (union_subset hfa hga), hf.add hg, hd, ?_⟩
  apply PiLp.ext
  intro p
  cases p with
  | none => exact (MemLp.toLp_add hf hg).symm
  | some p =>
    change (hdf p).toLp _ + (hdg p).toLp _ = (hd p).toLp _
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr ((hdf p).add (hdg p)) (hd p)
      (Filter.Eventually.of_forall fun x => (congrFun (liftedDerivative_add R hfs hgs p) x).symm)

theorem smoothCoreAt_smul {S : Set (Configuration X N)}
    {u : PiLp 2 (fun _ : Option (Fin N × Fin d) => Lp ℂ 2 (B.law.restrict S))}
    (c : ℂ) (hu : u ∈ smoothCoreAt B R S) :
    c • u ∈ smoothCoreAt B R S := by
  rcases hu with ⟨f, hfs, hfc, hfa, hf, hdf, rfl⟩
  have hd : ∀ p, MemLp (liftedDerivative R (c • f) p) 2 (B.law.restrict S) := by
    intro p
    rw [liftedDerivative_smul R hfs]
    exact (hdf p).const_smul c
  refine ⟨c • f, hfs.const_smul c, hfc.smul_left,
    (tsupport_smul_subset_right (fun _ => c) f).trans hfa, hf.const_smul c, hd, ?_⟩
  apply PiLp.ext
  intro p
  cases p with
  | none => exact (MemLp.toLp_const_smul c hf).symm
  | some p =>
    change c • (hdf p).toLp _ = (hd p).toLp _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr ((hdf p).const_smul c) (hd p)
      (Filter.Eventually.of_forall fun x => (congrFun (liftedDerivative_smul R hfs c p) x).symm)

/-- The given test jets form a complex submodule for every choice of charts. -/
def smoothCoreSubmodule (S : Set (Configuration X N)) :
    Submodule ℂ (PiLp 2 (fun _ : Option (Fin N × Fin d) => Lp ℂ 2 (B.law.restrict S))) where
  carrier := smoothCoreAt B R S
  zero_mem' := smoothCoreAt_zero B R S
  add_mem' := smoothCoreAt_add B R
  smul_mem' := by
    intro c u hu
    exact smoothCoreAt_smul B R c hu

/-- Completion takes place in the scalar-and-gradient norm specified in the frozen core. -/
def closedSectorCore (σ : Assignment N C) : Submodule ℂ (SectorJet (d := d) B σ) :=
  (smoothCoreSubmodule B R (colorAllowed B σ)).topologicalClosure

theorem closedSectorCore_carrier (σ : Assignment N C) :
    (closedSectorCore B R σ : Set (SectorJet (d := d) B σ)) =
      closure (sectorSmoothCore B R σ) := rfl

theorem closedSectorCore_isClosed (σ : Assignment N C) :
    IsClosed (closedSectorCore B R σ : Set (SectorJet (d := d) B σ)) :=
  isClosed_closure

end SFLean.Full.W.F2SAN007
