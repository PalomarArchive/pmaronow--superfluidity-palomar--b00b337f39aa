module

public import SFLean.W.RESID218.Torus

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
open SFLean.Full.W.AFD09

attribute [local irreducible] euclideanField torusField

theorem cyclic_integral (N : ℕ) (L : Length) (r : ℝ) (s t : Duration)
    (W : R3 → ℝ) (hW : boundedField (.torus L) W)
    (F : Start N → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, ∑ π : Equiv.Perm (Fin N), ∫⁻ Y,
      F Y * torusField N L r s W X Y * torusField N L r t W Y (fun i => X (π i))
      ∂startLaw N L ∂startLaw N L) =
    ∫⁻ Y, F Y * ∑ π : Equiv.Perm (Fin N),
      torusField N L r (addDuration s t) W Y (fun i => Y (π i)) ∂startLaw N L := by
  let : IsFiniteMeasure (startLaw N L) := ⟨SFLean.Full.W.PATH024.startLaw_finite N L⟩
  let G (π : Equiv.Perm (Fin N)) (p : Start N × Start N) :=
    F p.2 * torusField N L r s W p.1 p.2 *
      torusField N L r t W p.2 (fun i => p.1 (π i))
  have hG (π : Equiv.Perm (Fin N)) : Measurable (G π) := by
    exact ((hF.comp measurable_snd).mul
      (measurable_torusField N L r s W hW.1 hW.2.1)).mul
      ((measurable_torusField N L r t W hW.1 hW.2.1).comp
        (f := fun p : Start N × Start N => (p.2, fun i => p.1 (π i))) (by fun_prop))
  have hsum : Measurable (fun p => ∑ π : Equiv.Perm (Fin N), G π p) :=
    Finset.measurable_sum _ fun π _ => hG π
  calc
    _ = ∫⁻ X, ∫⁻ Y, ∑ π : Equiv.Perm (Fin N), G π (X,Y)
        ∂startLaw N L ∂startLaw N L := by
      apply lintegral_congr
      intro X
      exact (lintegral_finsetSum _ fun π _ => (hG π).comp
        (f := fun Y : Start N => (X,Y)) (measurable_const.prodMk measurable_id)).symm
    _ = ∫⁻ Y, ∫⁻ X, ∑ π : Equiv.Perm (Fin N), G π (X,Y)
        ∂startLaw N L ∂startLaw N L := lintegral_lintegral_swap hsum.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro Y
      have hGY (π : Equiv.Perm (Fin N)) : Measurable (fun X : Start N => G π (X,Y)) :=
        (hG π).comp (f := fun X : Start N => (X,Y)) (measurable_id.prodMk measurable_const)
      rw [lintegral_finsetSum Finset.univ fun π _ => hGY π]
      have hi (π : Equiv.Perm (Fin N)) :
          (∫⁻ X, G π (X,Y) ∂startLaw N L) =
            F Y * torusField N L r (addDuration s t) W Y (fun i => Y (π.symm i)) := by
        have hm : Measurable (fun X : Start N =>
            torusField N L r s W X Y * torusField N L r t W Y (fun i => X (π i))) :=
          ((measurable_torusField N L r s W hW.1 hW.2.1).of_uncurry_right).mul
            ((measurable_torusField N L r t W hW.1 hW.2.1).comp
              (f := fun X : Start N => (Y, fun i => X (π i))) (by fun_prop))
        change (∫⁻ X, F Y * torusField N L r s W X Y *
          torusField N L r t W Y (fun i => X (π i)) ∂startLaw N L) = _
        simp_rw [mul_assoc]
        rw [lintegral_const_mul (F Y) hm]
        congr 1
        calc
          _ = ∫⁻ X, torusField N L r s W Y X *
              torusField N L r t W X (fun i => Y (π.symm i)) ∂startLaw N L := by
            apply lintegral_congr
            intro X
            rw [torusField_reverse N L r s W hW.1 hW.2.1 hW.2.2 X Y,
              torusField_reverse N L r t W hW.1 hW.2.1 hW.2.2 Y]
            congr 1
            simpa only [Equiv.apply_symm_apply] using
              (torusField_permute N L r t W hW.1 hW.2.1
                (fun i => X (π i)) Y π.symm).symm
          _ = _ := (torusField_split N L r s t W hW.1 hW.2.1 hW.2.2 Y _).symm
      simp_rw [hi, ← Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp (Equiv.symmEquiv (Fin N) (Fin N))
        (fun π => torusField N L r (addDuration s t) W Y (fun i => Y (π i)))

end SFLean.Full.W.RESID218
