module

public import SFLean.W.CRM03.Resolvent

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace SFLean.Full.W.CRM03
open SFLean.Full.Thermal.Energy

theorem toLp_mem_carrier (g : Geometry) (hg : geometryValid g) (r : ℝ) (j : ℕ)
    (f : Config j → ℂ) (hf : MemLp f 2 (configLaw g j))
    (hs : Function.support f ⊆ allowed g r j univ) (hsy : symmetric j f) :
    hf.toLp f ∈ carrier g r j := by
  rw [THW018.mem_carrierSubmodule, THW018.CarrierDensityStatement_holds g hg]
  refine ⟨?_, fun _ π => ?_⟩
  · filter_upwards [hf.coeFn_toLp] with X hX
    intro hA
    rw [hX]
    exact Function.notMem_support.mp (fun h => hA (hs h))
  · have hcomp := (THW018.reindex_measurePreserving g j π).quasiMeasurePreserving.ae_eq_comp
      hf.coeFn_toLp
    filter_upwards [hcomp, hf.coeFn_toLp] with X hX hY
    exact hX.trans ((hsy π X).trans hY.symm)

theorem allowed_nonempty_of_sector (g : Geometry) (hg : geometryValid g) (r : ℝ) (j : ℕ)
    (hne : nonzeroSector g r j) : (allowed g r j univ).Nonempty := by
  by_contra h
  obtain ⟨u, hu, hn⟩ := hne
  have hp : u.1 ∈ physicalScalar g r j true := by
    rw [← THW018.CarrierDensityStatement_holds g hg]
    exact subset_closure ⟨u, hu, rfl⟩
  have hz : u.1 = 0 := by
    apply Lp.ext
    filter_upwards [hp.1, Lp.coeFn_zero ℂ 2 (configLaw g j)] with X hX h0
    exact (hX (fun hx => h ⟨X, hx⟩)).trans h0.symm
  simp [hz] at hn

end SFLean.Full.W.CRM03
