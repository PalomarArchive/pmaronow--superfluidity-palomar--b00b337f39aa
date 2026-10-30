module

public import SFLean.W.UFK16O.SplitOne
public import SFLean.W.HFKA04.Kernel

@[expose] public section

/-! The insertion split for arbitrary positive diagonal rates, by coordinate scaling. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK16O

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA SFLean.Full.Defs.Paths
open SFLean.Full.W.PATH018 (cutTime cutTime_val)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The duration before the inserted time. -/
def leftDur (t : Duration) (u : Time) (hu : 0 < u.val) : Duration :=
  ⟨t.val * u.val, mul_pos t.property hu⟩

/-- The duration after the inserted time. -/
def rightDur (t : Duration) (u : Time) (hu : u.val < 1) : Duration :=
  ⟨t.val * (1 - u.val), mul_pos t.property (sub_pos.mpr hu)⟩

theorem addDuration_left_right (t : Duration) (u : Time) (hu0 : 0 < u.val) (hu1 : u.val < 1) :
    addDuration (leftDur t u hu0) (rightDur t u hu1) = t := by
  apply Subtype.ext
  change t.val * u.val + t.val * (1 - u.val) = t.val
  ring

theorem cutTime_left_right (t : Duration) (u : Time) (hu0 : 0 < u.val) (hu1 : u.val < 1) :
    cutTime (leftDur t u hu0) (rightDur t u hu1) = u := by
  apply Subtype.ext
  rw [cutTime_val]
  change t.val * u.val / (t.val * u.val + t.val * (1 - u.val)) = u.val
  have ht := t.property
  rw [show t.val * u.val + t.val * (1 - u.val) = t.val by ring]
  field_simp

/-- Unit-rate split at a normalized time. -/
theorem split_one_at (G : Set (Euclidean ι)) (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hb : ∀ z, |V z| ≤ M)
    (t : Duration) (u : Time) (hu0 : 0 < u.val) (hu1 : u.val < 1) (x y : Euclidean ι) :
    insMass (fun _ => 1) G V t u x y =
      ∫ z, (zk (fun _ => 1) G (leftDur t u hu0) x z).re * V z *
        (zk (fun _ => 1) G (rightDur t u hu1) z y).re ∂euclideanLaw ι := by
  have h := split_signed_one G hG V hV M hb (leftDur t u hu0) (rightDur t u hu1) x y
  rwa [addDuration_left_right, cutTime_left_right] at h

/-- Change of variables under the diagonal scaling, without integrability hypotheses. -/
theorem scale_integral_any (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (F : Euclidean ι → ℝ) :
    ∫ z, F (diagonalScale κ z) ∂euclideanLaw ι =
      (W.HFKA04.scaleJacobian κ)⁻¹ * ∫ z, F z ∂euclideanLaw ι := by
  change (∫ z, F ((W.HFKA04.scaleEquiv κ hκ).toHomeomorph.toMeasurableEquiv z)
    ∂euclideanLaw ι) = _
  rw [← integral_map_equiv (W.HFKA04.scaleEquiv κ hκ).toHomeomorph.toMeasurableEquiv F,
    show (⇑(W.HFKA04.scaleEquiv κ hκ).toHomeomorph.toMeasurableEquiv) = diagonalScale κ from rfl,
    W.HFKA04.scale_map_law κ hκ, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.2 (W.HFKA04.scaleJacobian_pos hκ).le)]

theorem zk_scale_re (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι)) (τ : Duration)
    (x y : Euclidean ι) :
    (zk κ G τ (diagonalScale κ x) (diagonalScale κ y)).re =
      (W.HFKA04.scaleJacobian κ)⁻¹ * (zk (fun _ => 1) (scaledDomain κ G) τ x y).re := by
  have h := W.HFKA04.kernel_scale κ hκ G (fun _ => 0) τ x y
  change zk κ G τ (diagonalScale κ x) (diagonalScale κ y) =
    ((W.HFKA04.scaleJacobian κ)⁻¹ : ℂ) * zk (fun _ => 1) (scaledDomain κ G) τ x y at h
  rw [h, ← Complex.ofReal_inv, Complex.re_ofReal_mul]

theorem insMass_scale (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι))
    (V : Euclidean ι → ℝ) (t : Duration) (u : Time) (x y : Euclidean ι) :
    insMass κ G V t u (diagonalScale κ x) (diagonalScale κ y) =
      (W.HFKA04.scaleJacobian κ)⁻¹ *
        insMass (fun _ => 1) (scaledDomain κ G) (fun z => V (diagonalScale κ z)) t u x y := by
  unfold insMass
  rw [W.HFKA04.gaussian_scale κ hκ t x y, mul_assoc]
  congr 2
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  have hw := W.HFKA04.pathWeight_scale κ hκ G (fun _ => 0) t x y ω
  change pathWeight G (fun _ => 0) t (bridgePoint ι κ t (diagonalScale κ x)
    (diagonalScale κ y) ω) = pathWeight (scaledDomain κ G) (fun _ => 0) t
      (bridgePoint ι (fun _ => 1) t x y ω) at hw
  simp only []
  rw [hw, W.HFKA.diagonalScale_bridge ι κ hκ t x y ω u]

/-- The insertion split for arbitrary positive rates. -/
theorem split_general (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι)) (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hb : ∀ z, |V z| ≤ M)
    (t : Duration) (u : Time) (hu0 : 0 < u.val) (hu1 : u.val < 1) (x y : Euclidean ι) :
    insMass κ G V t u x y =
      ∫ z, (zk κ G (leftDur t u hu0) x z).re * V z *
        (zk κ G (rightDur t u hu1) z y).re ∂euclideanLaw ι := by
  let S := W.HFKA04.scaleEquiv κ hκ
  have hS : ∀ w, diagonalScale κ (S.symm w) = w := fun w => S.apply_symm_apply w
  set x' := S.symm x
  set y' := S.symm y
  rw [← hS x, ← hS y]
  have hG' : IsOpen (scaledDomain κ G) := W.HFKA.scaledDomain_open κ hG
  have hV' : Measurable (fun z => V (diagonalScale κ z)) :=
    hV.comp (W.HFKA.diagonalScale_continuous κ).measurable
  rw [insMass_scale κ hκ G V t u x' y',
    split_one_at (scaledDomain κ G) hG' _ hV' M (fun z => hb _) t u hu0 hu1 x' y']
  rw [← mul_inv_cancel_left₀ (W.HFKA04.scaleJacobian_pos hκ).ne'
    (∫ z, (zk κ G (leftDur t u hu0) (diagonalScale κ x') z).re * V z *
      (zk κ G (rightDur t u hu1) z (diagonalScale κ y')).re ∂euclideanLaw ι),
    ← scale_integral_any κ hκ (fun z => (zk κ G (leftDur t u hu0) (diagonalScale κ x') z).re *
      V z * (zk κ G (rightDur t u hu1) z (diagonalScale κ y')).re)]
  simp only [zk_scale_re κ hκ G]
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1
  funext z
  have hJ := (W.HFKA04.scaleJacobian_pos hκ).ne'
  field_simp

end SFLean.Full.W.UFK16O
