module

public import SFLean.Full.Fix2.SAND.Paths
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators ENNReal Topology

namespace SFLean.Full.W.F2SAN008

open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3 Time)

def sectorBridge (P : PathJob) (t : ℝ) (σ : Assignment P.q.N (P.nstar + 1))
    (x y : Configuration R3 P.q.N) :
    Measure (Fin P.q.N → SFLean.Full.Thermal.Slab.Path 1) :=
  Measure.pi (fun i : Fin P.q.N => SFLean.Full.Thermal.Slab.freeBridge P.q.geometry 1
    (kineticCoefficient 3 σ i * t) (fun _ => x i) (fun _ => y i))

def sectorSurvival (P : PathJob) (σ : Assignment P.q.N (P.nstar + 1)) :
    Set (Fin P.q.N → SFLean.Full.Thermal.Slab.Path 1) :=
  {w | ∀ u : Time, (fun i => SFLean.Full.Thermal.Slab.canonical P.q.geometry
    (w i u 0)) ∈ colorAllowed P.geometry σ}

theorem sector_duration_pos (P : PathJob) (t : ℝ) (ht : 0 < t)
    (σ : Assignment P.q.N (P.nstar + 1)) (i : Fin P.q.N) :
    0 < kineticCoefficient 3 σ i * t := by
  have hc : 0 < kineticCoefficient 3 σ i := by
    cases h : σ i <;> simp [kineticCoefficient, h]
  exact mul_pos hc ht

theorem sectorENN_eq (P : PathJob) (t : ℝ) (σ : Assignment P.q.N (P.nstar + 1))
    (x y : Configuration R3 P.q.N) :
    P.sectorENN t σ x y = ENNReal.ofReal (Real.exp (-t * sectorGap P.geometry σ)) *
      sectorBridge P t σ x y (sectorSurvival P σ) := rfl

theorem sector_finite_iff (P : PathJob) (t : ℝ) (σ : Assignment P.q.N (P.nstar + 1))
    (x y : Configuration R3 P.q.N) :
    P.sectorENN t σ x y ≠ ⊤ ↔ sectorBridge P t σ x y (sectorSurvival P σ) ≠ ⊤ := by
  rw [sectorENN_eq]
  simp [ENNReal.mul_eq_top, Real.exp_pos]

theorem sector_finite_real_formula (P : PathJob) (t : ℝ)
    (σ : Assignment P.q.N (P.nstar + 1)) (x y : Configuration R3 P.q.N)
    (hfinite : P.sectorENN t σ x y ≠ ⊤) :
    sectorBridge P t σ x y (sectorSurvival P σ) ≠ ⊤ ∧
      P.sector t σ x y = Real.exp (-t * sectorGap P.geometry σ) *
        (sectorBridge P t σ x y (sectorSurvival P σ)).toReal := by
  refine ⟨(sector_finite_iff P t σ x y).1 hfinite, ?_⟩
  simp only [PathJob.sector, sectorENN_eq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]

theorem sectorENN_le_freeMass (P : PathJob) (t : ℝ)
    (σ : Assignment P.q.N (P.nstar + 1)) (x y : Configuration R3 P.q.N) :
    P.sectorENN t σ x y ≤ ENNReal.ofReal (Real.exp (-t * sectorGap P.geometry σ)) *
      sectorBridge P t σ x y univ := by
  rw [sectorENN_eq]
  exact mul_le_mul_right (measure_mono (subset_univ _)) _

theorem kernelRepresents_congr {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ]
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (k l : Y → Y → ℝ)
    (hk : RealKernelRepresents μ T k)
    (hkl : ∀ᵐ xy ∂μ.prod μ, k xy.1 xy.2 = l xy.1 xy.2) :
    RealKernelRepresents μ T l := by
  refine ⟨hk.1.ae_eq (hkl.mono (fun _ h => congrArg Complex.ofReal h)), ?_⟩
  intro f
  filter_upwards [hk.2 f, Measure.ae_ae_of_ae_prod hkl] with x hx heq
  have hm : (fun y => (k x y : ℂ) * f y) =ᵐ[μ]
      (fun y => (l x y : ℂ) * f y) := heq.mono fun y hy => by
        dsimp
        rw [hy]
  exact ⟨hx.1.congr hm, hx.2.trans (integral_congr_ae hm)⟩

theorem kernelRepresents_smul {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (k : Y → Y → ℝ) (hk : RealKernelRepresents μ T k) (c : ℝ) :
    RealKernelRepresents μ ((c : ℂ) • T) (fun x y => c * k x y) := by
  refine ⟨?_, ?_⟩
  · simpa only [Complex.ofReal_mul] using hk.1.const_mul (c : ℂ)
  · intro f
    filter_upwards [hk.2 f, Lp.coeFn_smul (c : ℂ) (T f)] with x hx heq
    have hi : Integrable (fun y => ((c * k x y : ℝ) : ℂ) * f y) μ := by
      simpa only [Complex.ofReal_mul, mul_assoc] using hx.1.const_mul (c : ℂ)
    refine ⟨hi, ?_⟩
    change ((c : ℂ) • T f) x = _
    rw [heq, Pi.smul_apply, smul_eq_mul, hx.2, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by simp [mul_assoc]

end SFLean.Full.W.F2SAN008
