module

public import SFLean.W.RESID218.Finiteness

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID218
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM25

theorem timeLaw_interior : ∀ᵐ v ∂timeLaw, v ∈ Ioo (0 : ℝ) 1 := by
  rw [SFLean.Full.W.AFD09.timeLaw_eq_real, SFLean.Full.W.OPW001.realLebesgue_eq,
    ← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem loop_time_average (q : Parameters) (L : Length) (hg : q.geometry = .torus L)
    (N : ℕ) (W V : R3 → ℝ) (hW : boundedField q.geometry W)
    (hV : boundedField q.geometry V) :
    (∫⁻ x, ENNReal.ofReal (timePotential W x) *
      ENNReal.ofReal (Real.exp (beta q * timePotential V x)) ∂loopMeasure q N) =
    ∫⁻ v : ℝ, (∫⁻ x, ENNReal.ofReal (∑ i : Fin N, W (x (clampTime v) i)) *
      ENNReal.ofReal (Real.exp (beta q * timePotential V x)) ∂loopMeasure q N) ∂timeLaw := by
  let : IsFiniteMeasure (loopMeasure q N) := loop_finite q L hg N
  let : IsProbabilityMeasure timeLaw := SFLean.Full.W.AMM.timeLaw_probability
  have hpoint (x : Path N) : ENNReal.ofReal (timePotential W x) =
      ∫⁻ v : ℝ, ENNReal.ofReal (∑ i : Fin N, W (x (clampTime v) i)) ∂timeLaw := by
    rw [SFLean.Full.W.AMM25.timePotential_eq hW]
    exact ofReal_integral_eq_lintegral_ofReal
      (SFLean.Full.W.AMM25.time_integrable hW.1 hW.2.1 x)
      (Filter.Eventually.of_forall fun v => Finset.sum_nonneg fun i _ => (hW.2.1 _).1)
  have hm : Measurable (fun p : Path N × ℝ =>
      ENNReal.ofReal (∑ i : Fin N, W (p.1 (clampTime p.2) i)) *
        ENNReal.ofReal (Real.exp (beta q * timePotential V p.1))) :=
    (SFLean.Full.W.AFD09.field_sum_measurable W hW.1).ennreal_ofReal.mul
      ((((SFLean.Full.W.AMM25.measurable_timePotential hV).comp measurable_fst).const_mul
        (beta q)).exp.ennreal_ofReal)
  calc
    _ = ∫⁻ x, ∫⁻ v : ℝ, ENNReal.ofReal (∑ i : Fin N, W (x (clampTime v) i)) *
        ENNReal.ofReal (Real.exp (beta q * timePotential V x)) ∂timeLaw ∂loopMeasure q N := by
      apply lintegral_congr
      intro x
      rw [hpoint, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

theorem loop_insertion (q : Parameters) (L : Length) (hg : q.geometry = .torus L)
    (hb : 0 < beta q) (N : ℕ) (W V : R3 → ℝ) (hW : boundedField q.geometry W)
    (hV : boundedField q.geometry V) :
    (∫⁻ x, ENNReal.ofReal (timePotential W x) *
      ENNReal.ofReal (Real.exp (beta q * timePotential V x)) ∂loopMeasure q N) =
    ∫⁻ X, ENNReal.ofReal (∑ i : Fin N, W (X i)) *
      SFLean.Full.W.AMM25.diagonalWeight q N V X ∂positionLaw q.geometry N := by
  let : IsProbabilityMeasure timeLaw := SFLean.Full.W.AMM.timeLaw_probability
  have hperiod (Y : Start N) (k : Sector N) :
      ENNReal.ofReal (∑ i : Fin N, W (liftedEndpoint N L Y k i)) =
        ENNReal.ofReal (∑ i : Fin N, W (Y i)) := by
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (show boundedField (.torus L) W from hg ▸ hW).2.2 (Y i) (k i)
  rw [loop_time_average q L hg N W V hW hV]
  calc
    _ = ∫⁻ _v : ℝ, (∫⁻ X, ENNReal.ofReal (∑ i : Fin N, W (X i)) *
        SFLean.Full.W.AMM25.diagonalWeight q N V X ∂positionLaw q.geometry N) ∂timeLaw := by
      apply lintegral_congr_ae
      filter_upwards [timeLaw_interior] with v hv
      exact loop_time_marginal q L hg hb N V hV _
        (SFLean.Full.W.AMM25.field_sum_measurable hW.1).ennreal_ofReal hperiod v hv
    _ = _ := by simp

theorem LoopInsertionStatement_holds : SFLean.Full.Contrib.AMM25.LoopInsertionStatement := by
  intro q _hq J _hJ _hJN W hW u hu
  have h := loop_insertion (SFLean.Full.Contrib.SUPT.native q)
    (SFLean.Full.Contrib.SUPT.length q) rfl (inv_pos.mpr q.T.property) J W
    (fun y => u * W y) hW (SFLean.Full.W.AMM25.boundedField_smul hW hu)
  simpa only [SFLean.Full.W.AMM25.timePotential_smul hW u,
    SFLean.Full.W.AMM25.diagonalWeight, mul_assoc] using h

end SFLean.Full.W.RESID218
