module

public import SFLean.W.RESID218.Loop
public import SFLean.W.F2SAN005.BridgeProducts

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID218
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM25

theorem freeBridge_bound (N : ℕ) (L : Length) (u : ℝ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ X Y : Start N, freeBridge (.torus L) N u X Y univ ≤ B := by
  obtain ⟨C, _, hC⟩ := SFLean.Full.W.PATH009.GaussianLatticeBoundStatement_holds L (duration u)
  refine ⟨ENNReal.ofReal C ^ N, ENNReal.pow_lt_top ENNReal.ofReal_lt_top, ?_⟩
  intro X Y
  have he : freeBridge (.torus L) N u X Y univ =
      ∏ i, ∑' k : Fin 3 → ℤ, ENNReal.ofReal (heatDensity (duration u)
        (Y i - X i + L.val • integerVector k)) := by
    rw [freeBridge, Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [SFLean.Full.W.PATH005.euclidean_bridge_univ]
    unfold endpointWeight liftedEndpoint
    simp_rw [add_sub_right_comm]
    exact SFLean.Full.W.F2SAN005.tsum_fin_prod N (fun i k =>
      ENNReal.ofReal (heatDensity (duration u) (Y i - X i + L.val • integerVector k)))
  rw [he]
  calc
    _ ≤ ∏ _i : Fin N, ENNReal.ofReal C := Finset.prod_le_prod fun i _ => hC (Y i-X i)
    _ = _ := by simp

theorem loop_finite (q : Parameters) (L : Length) (hg : q.geometry = .torus L) (N : ℕ) :
    IsFiniteMeasure (loopMeasure q N) := by
  obtain ⟨B, hB, hb⟩ := freeBridge_bound N L (beta q)
  have hopen : IsOpen (physicalRegion q.geometry) := by rw [hg]; exact isOpen_univ
  have he := SFLean.Full.W.AMM25.lintegral_loop q N hopen (fun _ => 1) measurable_const
  simp only [lintegral_one, Measure.restrict_apply_univ] at he
  constructor
  calc
    _ = (N.factorial : ℝ≥0∞)⁻¹ * ∫⁻ X, ∑ π : Equiv.Perm (Fin N),
        freeBridge q.geometry N (beta q) X (fun i => X (π i))
          (survival q.geometry N (radius q)) ∂positionLaw q.geometry N := he
    _ ≤ (N.factorial : ℝ≥0∞)⁻¹ * ∫⁻ _X : Start N, ∑ _π : Equiv.Perm (Fin N), B
        ∂positionLaw q.geometry N := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro X
      apply Finset.sum_le_sum
      intro π _
      exact (measure_mono (subset_univ _)).trans (hg ▸ hb X (fun i => X (π i)))
    _ < ⊤ := by
      rw [lintegral_const]
      apply ENNReal.mul_lt_top
      · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero N) |>.lt_top
      · apply ENNReal.mul_lt_top
        · exact (ENNReal.sum_ne_top.mpr fun _ _ => hB.ne).lt_top
        · simpa only [hg, positionLaw] using SFLean.Full.W.PATH024.startLaw_finite N L

end SFLean.Full.W.RESID218
