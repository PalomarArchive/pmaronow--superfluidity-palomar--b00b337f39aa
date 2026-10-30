module

public import SFLean.Full.Thermal.Spatial.QuantumLeaves
public import SFLean.W.THW071.ColorFactors

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW071
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def colorSectorMap {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (j : Fin (J+1)) :
    Scalar g J →L[ℂ] Scalar g J :=
  (Real.sqrt (Nat.choose J j.val) : ℂ) • colorMultiplier hm (firstLabels J j.val)

lemma colorSectorMap_coe {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (j : Fin (J+1)) (u : Scalar g J) :
    ∀ᵐ X ∂configLaw g J,
      colorSectorMap hm j u X = (Real.sqrt (Nat.choose J j.val) : ℂ) *
        (sectorFactor m j.val X : ℂ) * u X := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt (Nat.choose J j.val) : ℂ)
      (colorMultiplier hm (firstLabels J j.val) u),
    colorMultiplier_coe hm (firstLabels J j.val) u] with X hsmul hmul
  change ((Real.sqrt (Nat.choose J j.val) : ℂ) •
    colorMultiplier hm (firstLabels J j.val) u) X = _
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hmul, colorFactor_firstLabels, mul_assoc]

lemma colorSectorMap_norm_sq {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (j : Fin (J+1)) (u : Scalar g J) :
    ‖colorSectorMap hm j u‖ ^ 2 = (Nat.choose J j.val : ℝ) *
      ‖colorMultiplier hm (firstLabels J j.val) u‖ ^ 2 := by
  change ‖(Real.sqrt (Nat.choose J j.val) : ℂ) •
    colorMultiplier hm (firstLabels J j.val) u‖ ^ 2 = _
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg _)]

theorem ColorSectorIsometryStatement_holds :
    SFLean.Full.Thermal.Spatial.ColorSectorIsometryStatement := by
  intro g J m O hm
  refine ⟨colorSectorMap hm, colorSectorMap_coe hm, ?_⟩
  intro u hu
  simp_rw [colorSectorMap_norm_sq]
  exact colorMultiplier_numberSectors hm u (hu.2 rfl)

end SFLean.Full.W.THW071
