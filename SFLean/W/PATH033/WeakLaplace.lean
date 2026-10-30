module

public import SFLean.Full.Winding.ScalingNodes
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.PATH033

open SFLean.Full.Defs.Paths SFLean.Full.Winding

/-- A uniform integral bound for a nonnegative continuous function passes to a weak limit. -/
theorem weak_lintegral_bound
    (ν : ℕ → Measure R3) (νInf : Measure R3)
    (hν : ∀ k, IsProbabilityMeasure (ν k)) (hInf : IsProbabilityMeasure νInf)
    (hconv : weaklyConverges ν νInf) (f : R3 → ℝ)
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ k, ∫⁻ x, ENNReal.ofReal (f x) ∂ν k ≤ ENNReal.ofReal C) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂νInf ≤ ENNReal.ofReal C := by
  let : ∀ k, IsProbabilityMeasure (ν k) := hν
  let : IsProbabilityMeasure νInf := hInf
  have key : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (f x) n) ∂νInf ≤
      ENNReal.ofReal C := by
    intro n
    let g : BoundedContinuousFunction R3 ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => min (f x) n) (hf.min continuous_const) n (by
          intro x
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf0 x) (Nat.cast_nonneg n))]
          exact min_le_right _ _)
    have hg0 : ∀ x, 0 ≤ g x := fun x => le_min (hf0 x) (Nat.cast_nonneg n)
    have hk : ∀ k, ∫ x, g x ∂ν k ≤ C := by
      intro k
      have hle : ∫⁻ x, ENNReal.ofReal (g x) ∂ν k ≤ ENNReal.ofReal C :=
        (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (min_le_left _ _))).trans
          (hbound k)
      rw [← ofReal_integral_eq_lintegral_ofReal (g.integrable (ν k))
        (ae_of_all _ hg0)] at hle
      exact (ENNReal.ofReal_le_ofReal_iff hC).mp hle
    have hlim : ∫ x, g x ∂νInf ≤ C := le_of_tendsto' (hconv g) hk
    have heq : ∫⁻ x, ENNReal.ofReal (min (f x) n) ∂νInf =
        ENNReal.ofReal (∫ x, g x ∂νInf) :=
      (ofReal_integral_eq_lintegral_ofReal (g.integrable νInf) (ae_of_all _ hg0)).symm
    rw [heq]
    exact ENNReal.ofReal_le_ofReal hlim
  have hsup : ∀ x, ⨆ n : ℕ, ENNReal.ofReal (min (f x) n) = ENNReal.ofReal (f x) := by
    intro x
    apply le_antisymm
    · exact iSup_le (fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    · refine le_iSup_of_le ⌈f x⌉₊ ?_
      rw [min_eq_left (Nat.le_ceil _)]
  have hmono : Monotone (fun (n : ℕ) (x : R3) => ENNReal.ofReal (min (f x) n)) := by
    intro m n hmn x
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hmn))
  calc
    ∫⁻ x, ENNReal.ofReal (f x) ∂νInf =
        ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (min (f x) n) ∂νInf := by simp_rw [hsup]
    _ = ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (f x) n) ∂νInf :=
      lintegral_iSup (fun n => (hf.min continuous_const).measurable.ennreal_ofReal) hmono
    _ ≤ ENNReal.ofReal C := iSup_le key

/-- Weak probability limits preserve the stated sub-Gaussian Laplace bound. -/
theorem WeakLaplaceStatement_holds : SFLean.Full.Winding.WeakLaplaceStatement := by
  intro ν νInf q _hq hν hInf hconv t
  apply weak_lintegral_bound ν νInf (fun k => (hν k).1) hInf hconv
    (fun x => Real.exp (inner ℝ t x))
    (Real.continuous_exp.comp (continuous_const.inner continuous_id))
    (fun x => (Real.exp_pos _).le) (Real.exp (q * ‖t‖ ^ 2)) (Real.exp_pos _).le
  intro k
  exact (hν k).2 t

end SFLean.Full.W.PATH033
