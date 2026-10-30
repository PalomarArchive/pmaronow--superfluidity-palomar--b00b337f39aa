module

public import SFLean.W.FKW1.GaussianFatou
public import SFLean.W.FKW1.SmoothClosure
public import SFLean.W.FKW1.Approximation

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.FKW1

open SFLean.Full.W.CC01.CFK SFLean.Full.Contrib.FKW1
attribute [local instance] formComplete

/-- Weak compactness preserves the sharp squared graph bound. -/
theorem free_lift_of_scalar_tendsto {N : ℕ} (g : ContainerL2 N)
    (u : ℕ → ContainerJet N) (hu : ∀ k, u k ∈ containerFormDomain N Set.univ (-1))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ k, ‖u k‖ ^ 2 ≤ B)
    (ht : Tendsto (fun k => scalar (u k)) atTop (𝓝 g)) :
    ∃ v : ContainerJet N, v ∈ containerFormDomain N Set.univ (-1) ∧
      scalar v = g ∧ ‖v‖ ^ 2 ≤ B := by
  let v (k : ℕ) : formSubmodule N Set.univ (-1) := ⟨u k, by
    change u k ∈ (formSubmodule N Set.univ (-1) : Set (ContainerJet N))
    rw [formSubmodule_eq]
    exact hu k⟩
  let J : formSubmodule N Set.univ (-1) →L[ℂ] ContainerL2 N :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) none).comp
      (formSubmodule N Set.univ (-1)).subtypeL
  have hn (k : ℕ) : ‖v k‖ ≤ Real.sqrt B :=
    (Real.le_sqrt (norm_nonneg _) hB).mpr (hb k)
  obtain ⟨w, hw, he⟩ := OAI.HardSphere.exists_bounded_lift_of_tendsto J v hn ht
  refine ⟨w, ?_, he, ?_⟩
  · rw [← formSubmodule_eq]
    exact w.property
  · calc
      ‖(w : ContainerJet N)‖ ^ 2 ≤ (Real.sqrt B) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hw
      _ = B := Real.sq_sqrt hB

/-- The Gaussian graph leaf follows from the remaining smoothing statement. -/
theorem freeGaussianGraphLift_of_smoothing
    (hsmooth : SmoothGaussianApproximationStatement) :
    SFLean.Full.Contrib.FKP.FreeGaussianGraphLiftStatement := by
  intro N g hsym C hC hinc
  obtain ⟨f, hm, hf, hi, hn, ht, henergy⟩ := hsmooth N g hsym
  have hb (k n : ℕ) : gaussianIncrementEnergy N (generatorTime n) (f k) ≤
      ENNReal.ofReal (2 * C * generatorTime n) :=
    (henergy k _ (generatorTime_pos n)).trans (hinc n)
  let hd (k : ℕ) (p : Direction N) : MemLp (ambientDerivative N (f k) p) 2 (ambientLaw N) :=
    smooth_gaussian_derivative_memLp (hf k) C (hb k) p
  let u (k : ℕ) : ContainerJet N :=
    makeJet ((hm k).toLp (f k)) (fun p => (hd k p).toLp (ambientDerivative N (f k) p))
  have hu (k : ℕ) : u k ∈ containerFormDomain N Set.univ (-1) :=
    SmoothFreeJetClosureStatement_holds N (f k) (hf k) (hi k) (hm k) (hd k)
  apply free_lift_of_scalar_tendsto g u hu (‖g‖ ^ 2 + C) (by positivity) _ ht
  intro k
  rw [jetNorm]
  change ‖(hm k).toLp (f k)‖ ^ 2 +
    (∑ p : Direction N, ‖(hd k p).toLp (ambientDerivative N (f k) p)‖ ^ 2) ≤ ‖g‖ ^ 2 + C
  exact add_le_add ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hn k))
    (smooth_gaussian_gradient_norm_le (hf k) C hC (hb k) (hd k))

theorem FreeGaussianGraphLiftStatement_holds :
    SFLean.Full.Contrib.FKP.FreeGaussianGraphLiftStatement :=
  freeGaussianGraphLift_of_smoothing SmoothGaussianApproximationStatement_holds

end SFLean.Full.W.FKW1
