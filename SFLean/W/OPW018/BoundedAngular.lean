module

public import SFLean.W.OPW018.AngularSupport
public import SFLean.W.OPW018.Rotating
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open SFLean.Full.Operators

namespace SFLean.Full.W.OPW018

def boundedCoefficient {N : ℕ} (n center : R3) (C : ℝ) (p : Direction N) : Ambient N → ℂ :=
  {X | ‖((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ)‖ ≤ C}.indicator
    (fun X => ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ))

theorem boundedCoefficient_memLp {N : ℕ} (n center : R3) (C : ℝ) (hC : 0 ≤ C)
    (p : Direction N) : MemLp (boundedCoefficient n center C p) ∞ (ambientLaw N) := by
  have hc := continuous_angular_coefficient n center p
  apply memLp_top_of_bound
    (hc.aestronglyMeasurable.indicator (isClosed_le hc.norm continuous_const).measurableSet) C
  exact Filter.Eventually.of_forall fun X => by
    simp only [indicator_apply]
    split_ifs with hX
    · exact hX
    · simpa only [norm_zero] using hC

def boundedMultiplier {N : ℕ} (n center : R3) (C : ℝ) (hC : 0 ≤ C) (p : Direction N) :
    ContainerL2 N →L[ℂ] ContainerL2 N :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (ambientLaw N) ∞ 2 2
    ((boundedCoefficient_memLp n center C hC p).toLp _)

def boundedAngularPair {N : ℕ} (n center : R3) (C : ℝ) (hC : 0 ≤ C)
    (v u : ContainerJet N) : ℂ :=
  ∑ p : Direction N, inner ℂ (scalar v)
    (boundedMultiplier n center C hC p ((-Complex.I) • gradient u p))

theorem boundedAngularPair_continuous {N : ℕ} (n center : R3) (C : ℝ) (hC : 0 ≤ C) :
    Continuous (fun z : ContainerJet N × ContainerJet N =>
      boundedAngularPair n center C hC z.1 z.2) := by
  have hs : Continuous (scalar (H := ContainerL2 N) (ι := Direction N)) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) none).continuous
  have hg (p : Direction N) : Continuous (fun u : ContainerJet N => gradient u p) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) (some p)).continuous
  apply continuous_finsetSum _ fun p _ => ?_
  exact (hs.comp continuous_fst).inner
    ((boundedMultiplier n center C hC p).continuous.comp
      (((hg p).comp continuous_snd).const_smul (-Complex.I)))

theorem boundedMultiplier_coe {N : ℕ} (n center : R3) (C : ℝ) (hC : 0 ≤ C)
    (p : Direction N) (u : ContainerL2 N) :
    (boundedMultiplier n center C hC p u : Ambient N → ℂ) =ᵐ[ambientLaw N]
      fun X => boundedCoefficient n center C p X * u X := by
  have hh := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((boundedCoefficient_memLp n center C hC p).toLp _) u
  filter_upwards [hh, (boundedCoefficient_memLp n center C hC p).coeFn_toLp] with X hX hcX
  exact hX.trans (by rw [hcX]; rfl)

theorem bounded_component_ae {N : ℕ} {U : Set R3} {a : ℝ}
    (n center : R3) (C : ℝ) (hC : 0 ≤ C) (p : Direction N)
    (hbound : ∀ X ∈ containerAllowed N U a,
      ‖((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ)‖ ≤ C)
    (v u : ContainerJet N) (hv : v ∈ containerFormDomain N U a) :
    (fun X => inner ℂ (scalar v X)
      (boundedMultiplier n center C hC p ((-Complex.I) • gradient u p) X)) =ᵐ[ambientLaw N]
    (fun X => star (scalar v X) *
      ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ) * (-Complex.I * gradient u p X)) := by
  let S : Set (Ambient N) :=
    {X | ‖((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ)‖ ≤ C}
  have hs := scalar_support S
    (isClosed_le (continuous_angular_coefficient n center p).norm continuous_const).measurableSet
    hbound v hv
  filter_upwards [hs, boundedMultiplier_coe n center C hC p ((-Complex.I) • gradient u p),
    Lp.coeFn_smul (-Complex.I) (gradient u p)] with X hsX hMX hgX
  rw [hMX, hgX]
  by_cases hX : X ∈ S
  · rw [show boundedCoefficient n center C p X =
      ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ) from indicator_of_mem hX _]
    simp only [RCLike.inner_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def]
    ring
  · rw [hsX hX]
    simp

theorem boundedAngularPair_eq {N : ℕ} {U : Set R3} {a : ℝ}
    (n center : R3) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ X ∈ containerAllowed N U a, ∀ p : Direction N,
      ‖((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ)‖ ≤ C)
    (v u : ContainerJet N) (hv : v ∈ containerFormDomain N U a) :
    boundedAngularPair n center C hC v u = angularPair n center v u := by
  have ha (p : Direction N) := bounded_component_ae n center C hC p
    (fun X hX => hbound X hX p) v u hv
  have hi (p : Direction N) := L2.integrable_inner (𝕜 := ℂ) (scalar v)
    (boundedMultiplier n center C hC p ((-Complex.I) • gradient u p))
  have ha_all : ∀ᵐ X ∂ambientLaw N, ∀ p : Direction N,
      inner ℂ (scalar v X)
        (boundedMultiplier n center C hC p ((-Complex.I) • gradient u p) X) =
      star (scalar v X) * ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ) *
        (-Complex.I * gradient u p X) := by
    rw [ae_all_iff]
    exact ha
  simp only [boundedAngularPair, L2.inner_def, angularPair_eq_integral]
  rw [← integral_finsetSum _ fun p _ => hi p]
  apply integral_congr_ae
  filter_upwards [ha_all] with X hX
  simp only [hX, angularIntegrand, Finset.mul_sum, mul_assoc]

theorem angular_coefficient_bound {N : ℕ} (U : Set R3) (a : ℝ)
    (hbounded : Bornology.IsBounded U) (n center : R3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X ∈ containerAllowed N U a, ∀ p : Direction N,
      ‖((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ)‖ ≤ C := by
  have hc : Continuous (fun x : R3 => cross3 n (x - center)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun c => continuous_cross_component n center c)
  obtain ⟨C, hC, hb⟩ := (hbounded.isCompact_closure.image hc).isBounded.exists_pos_norm_le
  refine ⟨C, hC.le, ?_⟩
  intro X hX p
  rw [Complex.norm_real]
  exact (PiLp.norm_apply_le (cross3 n (position X p.1 - center)) p.2).trans
    (hb _ ⟨position X p.1, subset_closure (hX.1 p.1), rfl⟩)

end SFLean.Full.W.OPW018
