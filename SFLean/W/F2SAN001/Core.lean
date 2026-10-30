module

public import SFLean.Full.Fix2.SAND.Dirichlet
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Topology

namespace SFLean.Full.W.F2SAN001
open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich

variable {X : Type} [MeasurableSpace X] [MetricSpace X]
variable {N C d : ℕ} (B : ColorGeometry X N C) (R : FlatCharts X d)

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
  have hd : ∀ p, MemLp (liftedDerivative R (0 : Configuration X N → ℂ) p)
      2 (B.law.restrict S) := by
    intro p
    rw [liftedDerivative_zero]
    exact MemLp.zero
  refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, MemLp.zero, hd, ?_⟩
  · simp
  · apply PiLp.ext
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
      (Filter.Eventually.of_forall fun x =>
        (congrFun (liftedDerivative_add R hfs hgs p) x).symm)

theorem smoothCoreAt_smul {S : Set (Configuration X N)} (c : ℂ)
    {u : PiLp 2 (fun _ : Option (Fin N × Fin d) => Lp ℂ 2 (B.law.restrict S))}
    (hu : u ∈ smoothCoreAt B R S) : c • u ∈ smoothCoreAt B R S := by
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
      (Filter.Eventually.of_forall fun x =>
        (congrFun (liftedDerivative_smul R hfs c p) x).symm)

def smoothCoreSubmodule (S : Set (Configuration X N)) :
    Submodule ℂ (PiLp 2 (fun _ : Option (Fin N × Fin d) => Lp ℂ 2 (B.law.restrict S))) where
  carrier := smoothCoreAt B R S
  zero_mem' := smoothCoreAt_zero B R S
  add_mem' := smoothCoreAt_add B R
  smul_mem' := smoothCoreAt_smul B R

def sectorClosedJets (σ : Assignment N C) : Submodule ℂ (SectorJet (d := d) B σ) :=
  (smoothCoreSubmodule B R (colorAllowed B σ)).topologicalClosure

theorem sectorClosedJets_carrier (σ : Assignment N C) :
    (sectorClosedJets B R σ : Set (SectorJet (d := d) B σ)) =
      closure (sectorSmoothCore B R σ) := rfl

theorem sectorClosedJets_isClosed (σ : Assignment N C) :
    IsClosed (sectorClosedJets B R σ : Set (SectorJet (d := d) B σ)) :=
  Submodule.isClosed_topologicalClosure _

theorem existsSectorGradients :
    ∃ grad : ∀ σ, SectorSpace B σ → (Fin N × Fin d) → SectorSpace B σ,
      ∀ σ f, (∃ z ∈ closure (sectorSmoothCore B R σ), z none = f) →
        assembledJet B σ f (grad σ f) ∈ closure (sectorSmoothCore B R σ) := by
  classical
  have h : ∀ (σ : Assignment N C) (f : SectorSpace B σ),
      ∃ g : (Fin N × Fin d) → SectorSpace B σ,
        (∃ z ∈ closure (sectorSmoothCore B R σ), z none = f) →
          assembledJet B σ f g ∈ closure (sectorSmoothCore B R σ) := by
    intro σ f
    by_cases hf : ∃ z ∈ closure (sectorSmoothCore B R σ), z none = f
    · obtain ⟨z, hz, hs⟩ := hf
      refine ⟨fun p => z (some p), ?_⟩
      intro _
      have he : assembledJet B σ f (fun p => z (some p)) = z := by
        apply PiLp.ext
        intro p
        cases p with
        | none => exact hs.symm
        | some p => rfl
      rw [he]
      exact hz
    · exact ⟨fun _ => 0, fun he => False.elim (hf he)⟩
  choose grad hgrad using h
  exact ⟨grad, hgrad⟩

end SFLean.Full.W.F2SAN001
