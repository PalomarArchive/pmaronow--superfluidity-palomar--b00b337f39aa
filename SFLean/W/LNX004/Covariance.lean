module

public import SFLean.Full.NCRI.AreaInputs
public import SFLean.W.SLW003.FullObservableMoments

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LNX004

open SFLean.Full.NCRI

theorem container_area_l2 : SFLean.Full.NCRI.ContainerAreaL2Statement := by
  intro Ω N L a T hΩ hN ha hconfig
  have hstd : SFLean.Full.Slabs.ContainerStanding N L a Ω :=
    ⟨hN, ha, hΩ.1, hΩ.2.1, hΩ.2.2, hconfig⟩
  obtain ⟨hz, hf⟩ := SFLean.Full.W.PATH005.ContainerNormalizerStatement_holds
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds
    SFLean.Full.W.SLW003.bridge_small_ball
    N L a Ω (beta T) hN ha hΩ.1 hΩ.2.1 hΩ.2.2 hconfig
  constructor
  · refine ⟨?_⟩
    change (SFLean.Full.Defs.Paths.containerPartition N L a Ω (beta T))⁻¹ *
      SFLean.Full.Defs.Paths.rawContainerBose N L a Ω (beta T) Set.univ = 1
    exact ENNReal.inv_mul_cancel hz hf
  · exact SFLean.Full.W.SLW003.container_moments N L a Ω 0 (beta T) hstd

theorem covariance_rayleigh {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → R3) (hf : MemLp f 2 μ) (n : R3) :
    SFLean.Full.Defs.Paths.rayleigh (SFLean.Full.Defs.Paths.covariance μ f) n =
      ProbabilityTheory.variance (fun x => inner ℝ n (f x)) μ := by
  have hc (i : Fin 3) : MemLp (fun x => n i * f x i) 2 μ :=
    (hf.eval_piLp i).const_mul (n i)
  have hsum : MemLp (fun x => ∑ i : Fin 3, n i * f x i) 2 μ :=
    memLp_finsetSum Finset.univ (fun i _ => hc i)
  have hinter : (fun x => inner ℝ n (f x)) =
      (fun x => ∑ i : Fin 3, n i * f x i) := by
    ext x
    simp [PiLp.inner_apply, mul_comm]
  rw [hinter, ← ProbabilityTheory.covariance_self hsum.aemeasurable,
    ProbabilityTheory.covariance_fun_sum_fun_sum hc hc]
  simp only [ProbabilityTheory.covariance_const_mul_left,
    ProbabilityTheory.covariance_const_mul_right,
    SFLean.Full.Defs.Paths.rayleigh, SFLean.Full.Defs.Paths.covariance]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem CovarianceRayleighStatement_holds :
    SFLean.Full.NCRI.CovarianceRayleighStatement := by
  intro Ω N L a T hΩ hN ha hconfig n
  obtain ⟨hp, hLp⟩ := container_area_l2 Ω N L a T hΩ hN ha hconfig
  let := hp
  exact covariance_rayleigh (law Ω N L a T) (area N) hLp n

end SFLean.Full.W.LNX004
