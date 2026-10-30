module

public import SFLean.Full.Contrib.RESID309.Coordinates

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.RESID309
open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.RESID309

theorem continuous_regularizedValue (a : Contrib.CMM.Application)
    (σ : Assignment a.q.N (a.nstar + 1)) : Continuous (regularizedValue a σ) := by
  have he : regularizedValue a σ = fun z =>
      F2SAN001.sectorJetKinetic a.geometry 3 σ z + ‖z none‖ ^ 2 :=
    funext (fun z => F2SAN001.sectorJet_shift_eq a.geometry 3 σ z)
  rw [he]
  have hp (p : Option (Fin a.q.N × Fin 3)) :
      Continuous (fun z : SectorJet (d := 3) a.geometry σ => z p) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ => SectorSpace a.geometry σ) p).continuous
  exact (continuous_finsetSum _ (fun i _ =>
    (continuous_finsetSum _ (fun j _ => ((hp (some (i,j))).norm.pow 2))).const_mul _)).add
      ((hp none).norm.pow 2)

theorem NativeFiniteCoordinateStatement_of_smoothCells
    (h : NativeSmoothCellEstimateStatement) : NativeFiniteCoordinateStatement := by
  intro a ha σ
  obtain ⟨C, hC, hF⟩ := h a ha σ
  refine ⟨C, hC, ?_⟩
  intro n hn
  obtain ⟨F, hF⟩ := hF n hn
  refine ⟨F.toLinearMap, ?_⟩
  have hc : IsClosed {z : SectorJet (d := 3) a.geometry σ |
      ‖z none‖ ^ 2 ≤ C / (n : ℝ) ^ 2 * regularizedValue a σ z + ∑ j, ‖F z j‖ ^ 2} :=
    isClosed_le
      (((PiLp.proj (𝕜 := ℂ) 2 (fun _ => SectorSpace a.geometry σ) none).continuous).norm.pow 2)
      (((continuous_regularizedValue a σ).const_mul _).add
        (continuous_finsetSum _ (fun j _ =>
          ((continuous_apply j).comp F.continuous).norm.pow 2)))
  have hall := closure_minimal hF hc
  intro z hz hzero
  have hb := hall hz
  change ‖z none‖ ^ 2 ≤ C / (n : ℝ) ^ 2 * regularizedValue a σ z +
    ∑ j, ‖F z j‖ ^ 2 at hb
  change F z = 0 at hzero
  simp only [hzero, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, add_zero] at hb
  have hn2 : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hn)
  have hh := (le_div_iff₀ hn2).mp
    (show ‖z none‖ ^ 2 ≤ C * regularizedValue a σ z / (n : ℝ) ^ 2 by
      simpa only [div_mul_eq_mul_div] using hb)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hC).mpr
  simpa only [div_mul_eq_mul_div, mul_comm] using hh

end SFLean.Full.W.RESID309
