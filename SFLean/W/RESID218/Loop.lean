module

public import SFLean.W.RESID218.Cyclic
public import SFLean.W.AMM25.Response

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
open SFLean.Full.W.AFD09

attribute [local irreducible] euclideanField torusField

theorem loop_cut (q : Parameters) (L : Length) (hg : q.geometry = .torus L)
    (N : ℕ) (s t : Duration) (hbeta : beta q = s.val + t.val)
    (W : R3 → ℝ) (hW : boundedField q.geometry W)
    (F : Start N → ℝ≥0∞) (hF : Measurable F)
    (hperiod : ∀ Y k, F (liftedEndpoint N L Y k) = F Y) :
    (∫⁻ x, F (x (prefixTime s t oneTime)) *
      ENNReal.ofReal (Real.exp (beta q * timePotential W x)) ∂loopMeasure q N) =
    ∫⁻ X, F X * SFLean.Full.W.AMM25.diagonalWeight q N W X
      ∂positionLaw q.geometry N := by
  have hopen : IsOpen (physicalRegion q.geometry) := by rw [hg]; exact isOpen_univ
  have hWt : boundedField (.torus L) W := hg ▸ hW
  have hm : Measurable (fun x : Path N => F (x (prefixTime s t oneTime)) *
      ENNReal.ofReal (Real.exp (beta q * timePotential W x))) :=
    (hF.comp (ContinuousMap.measurable_eval _)).mul
      (((SFLean.Full.W.AMM25.measurable_timePotential hW).const_mul (beta q)).exp.ennreal_ofReal)
  have hcut (X Z : Start N) :
      (∫⁻ x in survival q.geometry N (radius q), F (x (prefixTime s t oneTime)) *
        ENNReal.ofReal (Real.exp (beta q * timePotential W x))
        ∂freeBridge q.geometry N (beta q) X Z) =
      ∫⁻ Y, F Y * torusField N L (radius q) s W X Y *
        torusField N L (radius q) t W Y Z ∂startLaw N L := by
    rw [hg, hbeta, ← lintegral_indicator
      (SFLean.Full.W.F2SAN006.survival_open (.torus L) N (radius q) isOpen_univ).measurableSet]
    convert torus_cut N L (radius q) s t W hWt F hF hperiod X Z using 1
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ survival (.torus L) N (radius q)
    · simp [bridgeWeight, hx, addDuration]
    · simp [bridgeWeight, hx]
  rw [SFLean.Full.W.AMM25.lintegral_loop q N hopen _ hm]
  simp_rw [hcut]
  simp only [SFLean.Full.W.AMM25.diagonalWeight, hg, positionLaw]
  rw [cyclic_integral N L (radius q) s t W hWt F hF]
  rw [← lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero])]
  apply lintegral_congr
  intro X
  simp only [torusField_eq, addDuration, hbeta]
  ac_rfl

theorem loop_time_marginal (q : Parameters) (L : Length) (hg : q.geometry = .torus L)
    (hb : 0 < beta q) (N : ℕ) (W : R3 → ℝ) (hW : boundedField q.geometry W)
    (F : Start N → ℝ≥0∞) (hF : Measurable F)
    (hperiod : ∀ Y k, F (liftedEndpoint N L Y k) = F Y)
    (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ x, F (x (clampTime v)) *
      ENNReal.ofReal (Real.exp (beta q * timePotential W x)) ∂loopMeasure q N) =
    ∫⁻ X, F X * SFLean.Full.W.AMM25.diagonalWeight q N W X
      ∂positionLaw q.geometry N := by
  let s : Duration := ⟨beta q * v, mul_pos hb hv.1⟩
  let t : Duration := ⟨beta q * (1-v), mul_pos hb (sub_pos.mpr hv.2)⟩
  have he : beta q = s.val + t.val := by dsimp [s, t]; ring
  have ht : prefixTime s t oneTime = clampTime v := by
    apply Subtype.ext
    change s.val / (s.val + t.val) * 1 = min 1 (max 0 v)
    rw [← he, max_eq_right hv.1.le, min_eq_right hv.2.le]
    dsimp only [s]
    field_simp
  simpa only [ht] using loop_cut q L hg N s t he W hW F hF hperiod

end SFLean.Full.W.RESID218
