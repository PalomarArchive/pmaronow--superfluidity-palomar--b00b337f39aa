module

public import SFLean.W.AFD34.Counts
public import SFLean.Full.Contrib.AFD34.Marginal

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD34
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW071

theorem sector_observable_zero_weight {g : Geometry} {J : ℕ} {r : ℝ}
    (σ : State g J) (hσ : stateValid r univ σ) {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (l : LocalizationData g J)
    (hl : localizationRelation σ m l) (j : Fin (J+1)) (hz : l.weight j = 0)
    (F : Config J → ℝ) :
    expect σ (fun X => sectorFactor m j.val X ^ 2 * F X) = 0 := by
  have hc : (Nat.choose J j.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)).ne'
  have hzint : expect σ (fun X => sectorFactor m j.val X ^ 2) = 0 := by
    have hw := hl.1 j
    rw [hz] at hw
    exact (mul_eq_zero.mp hw.symm).resolve_left hc
  have hi : Integrable (fun X => sectorFactor m j.val X ^ 2) (positionLaw σ) := by
    simpa only [SFLean.Full.W.THW063.sectorFactor_sq, firstLabels] using
      SFLean.Full.W.THW063.subsetMask_integrable hm σ hσ (firstLabels J j.val)
  have hae : (fun X => sectorFactor m j.val X ^ 2) =ᵐ[positionLaw σ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun X => sq_nonneg _) hi).mp hzint
  calc
    _ = ∫ _X : Config J, (0 : ℝ) ∂positionLaw σ := by
      apply integral_congr_ae
      filter_upwards [hae] with X hX
      simp only [Pi.zero_apply] at hX
      simp only [hX, zero_mul]
    _ = 0 := integral_zero _ _

theorem inside_observable_all
    (hobs : SFLean.Full.Contrib.AFD34.InsideObservableStatement)
    (q : SFLean.Full.Contrib.SUPT.Job)
    (hp : parametersValid (SFLean.Full.Contrib.AFD.energy q))
    (J : ℕ) (O : Set Point) (m : Masks)
    (σ : State (SFLean.Full.Contrib.AFD.energy q).geometry J) l
    (hm : masksValid (SFLean.Full.Contrib.AFD.energy q).geometry O m)
    (hσ : stateValid (radius (SFLean.Full.Contrib.AFD.energy q)) univ σ)
    (hk : finiteKinetic σ) (hl : localizationRelation σ m l)
    (hv : localizationValid (SFLean.Full.Contrib.AFD.energy q) O l)
    (j : Fin (J+1)) (f : Config j.val → ℝ)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ X, |f X| ≤ C) :
    l.weight j * expect (l.inside j) f =
      (Nat.choose J j.val : ℝ) * expect σ (fun X =>
        sectorFactor m j.val X ^ 2 *
          f (fun i => X (Fin.castLE (Nat.le_of_lt_succ j.isLt) i))) := by
  by_cases hj : 0 < l.weight j
  · exact hobs q hp J O m σ l hm hσ hk hl hv j hj f hf hb
  · have hz : l.weight j = 0 := le_antisymm (le_of_not_gt hj) (hv.1 j)
    rw [sector_observable_zero_weight σ hσ hm l hl j hz, hz, zero_mul, mul_zero]

end SFLean.Full.W.AFD34
