module

public import SFLean.W.HFKA01.GaussianFatou
public import SFLean.W.HFKA01.SmoothClosure
public import SFLean.W.HFKA01.Approximation
public import SFLean.W.HFKA01.FormDomain

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA01



/-- Weak compactness preserves the sharp squared graph bound. -/
theorem free_lift_of_scalar_tendsto {ι : Type} [Fintype ι] [DecidableEq ι] (g : EuclideanL2 ι)
    (u : ℕ → Jet ι) (hu : ∀ k, u k ∈ euclideanFormDomain ι Set.univ)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ k, ‖u k‖ ^ 2 ≤ B)
    (ht : Tendsto (fun k => scalar (u k)) atTop (𝓝 g)) :
    ∃ v : Jet ι, v ∈ euclideanFormDomain ι Set.univ ∧
      scalar v = g ∧ ‖v‖ ^ 2 ≤ B := by
  let : CompleteSpace (formSubmodule ι Set.univ) :=
    (show IsClosed (formSubmodule ι Set.univ : Set (Jet ι)) by
      rw [formSubmodule_eq]
      exact isClosed_closure).completeSpace_coe
  let v (k : ℕ) : formSubmodule ι Set.univ := ⟨u k, by
    change u k ∈ (formSubmodule ι Set.univ : Set (Jet ι))
    rw [formSubmodule_eq]
    exact hu k⟩
  let J : formSubmodule ι Set.univ →L[ℂ] EuclideanL2 ι :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (ι) => EuclideanL2 ι) none).comp
      (formSubmodule ι Set.univ).subtypeL
  have hn (k : ℕ) : ‖v k‖ ≤ Real.sqrt B :=
    (Real.le_sqrt (norm_nonneg _) hB).mpr (hb k)
  obtain ⟨w, hw, he⟩ := OAI.HardSphere.exists_bounded_lift_of_tendsto J v hn ht
  refine ⟨w, ?_, he, ?_⟩
  · rw [← formSubmodule_eq]
    exact w.property
  · calc
      ‖(w : Jet ι)‖ ^ 2 ≤ (Real.sqrt B) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hw
      _ = B := Real.sq_sqrt hB

/-- The sharp whole-space graph estimate for every finite coordinate type. -/
theorem EuclideanFreeGaussianGraphStatement_holds :
    SFLean.Full.Contrib.HFKA.EuclideanFreeGaussianGraphStatement := by
  intro ι _ _ g C hC hinc
  obtain ⟨f, hm, hf, hn, ht, henergy⟩ := smoothGaussianApproximation ι g
  have hb (k n : ℕ) : gaussianIncrementEnergy ι (bufferTime n) (f k) ≤
      ENNReal.ofReal (2 * C * bufferTime n) :=
    (henergy k _ (bufferTime_pos n)).trans (hinc n)
  let hd (k : ℕ) (p : ι) : MemLp (euclideanDerivative ι (f k) p) 2 (euclideanLaw ι) :=
    smooth_gaussian_derivative_memLp (hf k) C (hb k) p
  let u (k : ℕ) : Jet ι :=
    makeJet ((hm k).toLp (f k)) (fun p => (hd k p).toLp (euclideanDerivative ι (f k) p))
  have hu (k : ℕ) : u k ∈ euclideanFormDomain ι Set.univ :=
    smooth_free_jet_closure ι (f k) (hf k) (hm k) (hd k)
  apply free_lift_of_scalar_tendsto g u hu (‖g‖ ^ 2 + C) (by positivity) _ ht
  intro k
  rw [jetNorm]
  change ‖(hm k).toLp (f k)‖ ^ 2 +
    (∑ p : ι, ‖(hd k p).toLp (euclideanDerivative ι (f k) p)‖ ^ 2) ≤ ‖g‖ ^ 2 + C
  exact add_le_add ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hn k))
    (smooth_gaussian_gradient_norm_le (hf k) C hC (hb k) (hd k))

end SFLean.Full.W.HFKA01
