module

public import SFLean.W.RESID329.PointApproximation
public import SFLean.W.RESID329.Limits

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.RESID329

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.RESID329

theorem InsideMaskCoreApproximationStatement_of_pointSupportApproximation
    (h : PointSupportApproximationStatement) :
    SFLean.Full.Contrib.RESID223.InsideMaskCoreApproximationStatement := by
  intro g _ r O _ m hm i _ u hu
  obtain ⟨K₀, hi, _⟩ := hm.1
  have hb : ∀ x, |m.inside x| ≤ 1 := fun x => by
    simpa [SFLean.Full.W.AFD27.choice] using
      SFLean.Full.W.AFD27.choice_abs_le_one hm true x
  obtain ⟨a, K, ha, hl, hd⟩ := h g m.inside ⟨K₀, hi⟩ hb hm.2.1
  refine ⟨fun n => pointProductJet (ha n).2.2.2.2 (ha n).2.2.2.1 u, ?_, ?_⟩
  · intro n
    exact pointProductJet_mem_smoothCore (ha n).2.2.2.2 (ha n).2.2.2.1
      (ha n).1 (ha n).2.1 ((ha n).2.2.1.trans hm.2.2.2.2) hu
  · rw [← pointProductJet_inside hm hi hb u]
    exact pointProductJet_tendsto (fun n => (ha n).2.2.2.2)
      (fun n => (ha n).2.2.2.1) hi hb hl hd u

theorem InsideMaskCoreApproximationStatement_holds :
    SFLean.Full.Contrib.RESID223.InsideMaskCoreApproximationStatement :=
  InsideMaskCoreApproximationStatement_of_pointSupportApproximation
    PointSupportApproximationStatement_holds

end SFLean.Full.W.RESID329
