module

public import SFLean.W.RESID314.Kernel

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID314
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM25 (loopMeasure)

attribute [local irreducible] fieldKernel

theorem cyclic_field_integral (g : Geometry) (N : ℕ) (r : ℝ) (s t : Duration)
    (hg : IsOpen (physicalRegion g)) {V : R3 → ℝ} (hV : boundedField g V)
    (π : Equiv.Perm (Fin N)) (F : Start N → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, ∫⁻ Y, F Y *
      (fieldKernel g N r s.val V X Y * fieldKernel g N r t.val V Y (fun i => X (π i)))
      ∂positionLaw g N ∂positionLaw g N) =
    ∫⁻ Y, F Y * fieldKernel g N r (s.val+t.val) V Y (fun i => Y (π i))
      ∂positionLaw g N := by
  let := F2SAN006.positionLaw_sfinite g N
  have hs := measurable_fieldKernel g N r s.val hg hV
  have ht := measurable_fieldKernel g N r t.val hg hV
  have hfirst (X Y : Start N) :
      fieldKernel g N r t.val V Y (fun i => X (π i)) =
        fieldKernel g N r t.val V (fun i => Y (π.symm i)) X := by
    simpa only [Equiv.symm_apply_apply] using
      fieldKernel_permute g N r t hg hV (fun i => Y (π.symm i)) X π
  have hm : Measurable (fun p : Start N × Start N => F p.2 *
      (fieldKernel g N r s.val V p.1 p.2 *
      fieldKernel g N r t.val V p.2 (fun i => p.1 (π i)))) :=
    (hF.comp measurable_snd).mul (hs.mul (ht.comp
      (show Measurable (fun p : Start N × Start N => (p.2, fun i => p.1 (π i)))
        by fun_prop)))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro Y
  have hp : Measurable (fun X : Start N => fieldKernel g N r s.val V X Y *
      fieldKernel g N r t.val V Y (fun i => X (π i))) :=
    hs.of_uncurry_right.mul (ht.comp
      (show Measurable (fun X : Start N => (Y, fun i => X (π i))) by fun_prop))
  rw [lintegral_const_mul _ hp]
  congr 1
  calc
    _ = ∫⁻ X, fieldKernel g N r t.val V (fun i => Y (π.symm i)) X *
        fieldKernel g N r s.val V X Y ∂positionLaw g N := by
      apply lintegral_congr
      intro X
      rw [hfirst, mul_comm]
    _ = fieldKernel g N r (t.val+s.val) V (fun i => Y (π.symm i)) Y :=
      fieldKernel_split g N r t s hg hV _ Y
    _ = _ := by
      rw [add_comm t.val s.val]
      have h := (fieldKernel_permute g N r (addDuration s t) hg hV
        (fun i => Y (π.symm i)) Y π).symm
      simp only [Equiv.symm_apply_apply] at h
      exact h

theorem marked_field_split_restrict (g : Geometry) (N : ℕ) (r : ℝ) (s t : Duration)
    (hg : IsOpen (physicalRegion g)) {V : R3 → ℝ} (hV : boundedField g V)
    (X Z : Start N) (F : Start N → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x in survival g N r, F (configurationAt g x (prefixTime s t oneTime)) *
      ENNReal.ofReal (Real.exp ((s.val+t.val) * timePotential V x))
      ∂freeBridge g N (s.val+t.val) X Z) =
    ∫⁻ Y, F (fun i => canonical g (Y i)) *
      (fieldKernel g N r s.val V X Y * fieldKernel g N r t.val V Y Z)
      ∂positionLaw g N := by
  classical
  rw [← marked_field_split g N r s t hg hV X Z F hF,
    ← lintegral_indicator (F2SAN006.survival_open g N r hg).measurableSet]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ survival g N r
  · simp [pathWeight, Set.indicator, hx, addDuration]
  · simp [pathWeight, Set.indicator, hx]

theorem loop_cut_weighted (q : Parameters) (J : ℕ)
    (hg : IsOpen (physicalRegion q.geometry)) {V : R3 → ℝ}
    (hV : boundedField q.geometry V) (s t : Duration) (hst : s.val+t.val = beta q)
    (F : Start J → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (configurationAt q.geometry x (prefixTime s t oneTime)) *
      ENNReal.ofReal (Real.exp (beta q * timePotential V x)) ∂loopMeasure q J) =
    ∫⁻ Y, F (fun i => canonical q.geometry (Y i)) * AMM25.diagonalWeight q J V Y
      ∂positionLaw q.geometry J := by
  let := F2SAN006.positionLaw_sfinite q.geometry J
  have hFc : Measurable (fun Y : Start J => F (fun i => canonical q.geometry (Y i))) :=
    hF.comp (CMM25.measurable_configuration_canonical q.geometry J)
  have hs := measurable_fieldKernel q.geometry J (radius q) s.val hg hV
  have ht := measurable_fieldKernel q.geometry J (radius q) t.val hg hV
  let H (π : Equiv.Perm (Fin J)) (p : Start J × Start J) : ℝ≥0∞ :=
    F (fun i => canonical q.geometry (p.2 i)) *
      (fieldKernel q.geometry J (radius q) s.val V p.1 p.2 *
      fieldKernel q.geometry J (radius q) t.val V p.2 (fun i => p.1 (π i)))
  have hH (π : Equiv.Perm (Fin J)) : Measurable (H π) :=
    (hFc.comp measurable_snd).mul (hs.mul (ht.comp
      (show Measurable (fun p : Start J × Start J => (p.2, fun i => p.1 (π i)))
        by fun_prop)))
  have hcut : Measurable (fun x : Path J =>
      F (configurationAt q.geometry x (prefixTime s t oneTime)) *
      ENNReal.ofReal (Real.exp (beta q * timePotential V x))) :=
    (hF.comp (CMM25.measurable_configurationAt q.geometry J _)).mul
      ((AMM25.measurable_timePotential hV).const_mul (beta q)).exp.ennreal_ofReal
  rw [AMM25.lintegral_loop q J hg _ hcut]
  have hsplit (X : Start J) (π : Equiv.Perm (Fin J)) :
      (∫⁻ x in survival q.geometry J (radius q),
        F (configurationAt q.geometry x (prefixTime s t oneTime)) *
          ENNReal.ofReal (Real.exp (beta q * timePotential V x))
          ∂freeBridge q.geometry J (beta q) X (fun i => X (π i))) =
      ∫⁻ Y, H π (X,Y) ∂positionLaw q.geometry J := by
    rw [← hst]
    exact marked_field_split_restrict q.geometry J (radius q) s t hg hV X _ F hF
  simp_rw [hsplit]
  rw [lintegral_finsetSum _ (fun π _ => (hH π).lintegral_prod_right')]
  have hcyclic (π : Equiv.Perm (Fin J)) :
      (∫⁻ X, ∫⁻ Y, H π (X,Y) ∂positionLaw q.geometry J ∂positionLaw q.geometry J) =
      ∫⁻ Y, F (fun i => canonical q.geometry (Y i)) *
        fieldKernel q.geometry J (radius q) (beta q) V Y (fun i => Y (π i))
        ∂positionLaw q.geometry J := by
    rw [← hst]
    exact cyclic_field_integral q.geometry J (radius q) s t hg hV π _ hFc
  simp_rw [hcyclic]
  have hm (π : Equiv.Perm (Fin J)) : Measurable (fun Y : Start J =>
      F (fun i => canonical q.geometry (Y i)) *
      fieldKernel q.geometry J (radius q) (beta q) V Y (fun i => Y (π i))) :=
    hFc.mul ((measurable_fieldKernel q.geometry J (radius q) (beta q) hg hV).comp
      (show Measurable (fun Y : Start J => (Y, fun i => Y (π i))) by fun_prop))
  rw [← lintegral_finsetSum _ (fun π _ => hm π)]
  simp_rw [← Finset.mul_sum]
  rw [← lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero])]
  apply lintegral_congr
  intro Y
  dsimp only [AMM25.diagonalWeight]
  ac_rfl

end SFLean.Full.W.RESID314
