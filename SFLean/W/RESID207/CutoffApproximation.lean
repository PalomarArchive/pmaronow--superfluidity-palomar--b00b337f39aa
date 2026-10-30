module

public import SFLean.W.ACAL40.Measures
public import SFLean.W.ACAL25.Geometry
public import SFLean.W.ACAL25.Calculus
public import SFLean.W.ACAL28.Regions

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ContDiff BigOperators

namespace SFLean.Full.W.RESID207
open Thermal.Energy Thermal.Spatial ACAL25

def pointPeriodic (g : Geometry) (f : Point → ℝ) : Prop :=
  match g with
  | .container _ => True
  | .torus L => ∀ (z : Fin 3 → ℤ) x, f (fun c => x c + L.val * (z c : ℝ)) = f x

def ramp (a b t : ℝ) : ℝ := max 0 (min 1 ((b-t)/(b-a)))

theorem ramp_mem (a b t : ℝ) : ramp a b t ∈ Icc 0 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem ramp_one {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : ramp a b t = 1 := by
  have he : 1 ≤ (b-t)/(b-a) := (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  simp [ramp, min_eq_left he]

theorem ramp_zero {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : ramp a b t = 0 := by
  have he : (b-t)/(b-a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [ramp, min_le_iff.mpr (Or.inr he)]

theorem ramp_lipschitz (a b : ℝ) : LipschitzWith ‖(b-a)⁻¹‖₊ (ramp a b) := by
  have h := lipschitz_const_mul ((b-a)⁻¹)
    ((LipschitzWith.const (b : ℝ)).sub (LipschitzWith.id (α := ℝ)))
  have hl := (LipschitzWith.const (0 : ℝ)).max ((LipschitzWith.const (1 : ℝ)).min h)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [ramp, div_eq_mul_inv, mul_comm] using hl.dist_le_mul x y

def centralRamp (g : Geometry) (A : Finset Site) (a b : ℝ) (x : Point) : ℝ :=
  ∑ v ∈ A, ramp a b (siteRadius g v x)

theorem centralRamp_lipschitz (g : Geometry) (A : Finset Site) (a b : ℝ) :
    LipschitzWith (∑ _v ∈ A, ‖(b-a)⁻¹‖₊) (centralRamp g A a b) := by
  induction A using Finset.induction_on with
  | empty => simp [centralRamp]
  | @insert v A hv ih =>
    have hl := (ramp_lipschitz a b).comp (siteRadius_lipschitz g v)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [centralRamp, Finset.sum_insert hv, Function.comp_def] using (hl.add ih).dist_le_mul x y

theorem centralRamp_one_le (g : Geometry) (A : Finset Site) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) {x : Point} (hx : x ∈ ACAL28.closedCentral g A a) :
    1 ≤ centralRamp g A a b x := by
  obtain ⟨v, hv, hx⟩ := hx
  have hr := (siteRadius_le_iff g v x ha).2 hx
  have he := ramp_one hab hr
  rw [← he]
  exact Finset.single_le_sum (fun w _ => (ramp_mem a b (siteRadius g w x)).1) hv

theorem centralRamp_zero (g : Geometry) (A : Finset Site) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) {x : Point}
    (hx : x ∉ ACAL28.closedCentral g A b) : centralRamp g A a b x = 0 := by
  apply Finset.sum_eq_zero
  intro v hv
  apply ramp_zero hab
  by_contra hr
  apply hx
  exact ⟨v, hv, (siteRadius_le_iff g v x (ha.trans hab.le)).mp (le_of_not_ge hr)⟩

theorem centralRamp_periodic (g : Geometry) (A : Finset Site) (a b : ℝ) :
    pointPeriodic g (centralRamp g A a b) := by
  cases g with
  | container U => trivial
  | torus L =>
    intro z x
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    unfold siteRadius
    congr 1
    funext c
    exact coordinateDistance_periodic L x z v c

theorem mollified_pointPeriodic {g : Geometry} {f : Point → ℝ}
    (hf : pointPeriodic g f) (φ : ContDiffBump (0 : Point)) :
    pointPeriodic g (ACAL40.mollified euclideanLaw φ f) := by
  cases g with
  | container U => trivial
  | torus L =>
    intro z x
    change (∫ y, φ.normed euclideanLaw y *
      f ((fun c => x c + L.val * (z c : ℝ)) - y) ∂euclideanLaw) = _
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    have he : (fun c => x c + L.val * (z c : ℝ)) - y =
        (fun c => (x-y) c + L.val * (z c : ℝ)) := by
      ext c
      simp only [Pi.sub_apply]
      ring
    dsimp only
    rw [he, hf z (x-y)]
    rfl

end SFLean.Full.W.RESID207
