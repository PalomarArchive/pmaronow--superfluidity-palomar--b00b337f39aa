module

public import SFLean.W.OPW020.ComplexRellich

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology ENNReal BigOperators
namespace SFLean.Full.W.OPW020
open SFLean.Full.Operators

lemma coordinateEquiv_standard (N : ℕ) :
    MeasurePreserving (coordinateEquiv N) (standardLaw _) (ambientLaw N) := by
  have h := coordinateEquiv_measurePreserving N
  have hreal : realLebesgue = MeasureTheory.volume :=
    (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume
  rw [hreal] at h
  change MeasurePreserving (coordinateEquiv N) (Measure.pi (fun _ => MeasureTheory.volume)) (ambientLaw N)
  exact h

lemma coordinate_complexDerivative (N : ℕ) (f : Ambient N → ℂ)
    (hf : ContDiff ℝ ∞ f) (i : Fin (coordinateCount N)) (x : Fin (coordinateCount N) → ℝ) :
    complexDerivative (fun y => f (coordinateEquiv N y)) i x =
      ambientDerivative N f (coordinateIndex N i) (coordinateEquiv N x) := by
  have h := ((hf.differentiable (by simp) (coordinateEquiv N x)).hasFDerivAt.comp x
    (coordinateEquiv N).hasFDerivAt).fderiv
  simp only [Function.comp_def] at h
  change (fderiv ℝ (fun y => f (coordinateEquiv N y)) x) (Pi.single i 1) = _
  rw [h]
  change (fderiv ℝ f (coordinateEquiv N x)) (coordinateEquiv N (Pi.single i 1)) = _
  rw [coordinateEquiv_single]
  rfl

/-- The scalar components of bounded smooth jets supported in a cube have a Cauchy subsequence. -/
theorem smooth_cube_subsequence {N : ℕ} (hN : 0 < N) {R a : ℝ} (hR : 0 < R)
    (u : ℕ → ContainerJet N) (hu : ∀ j, u j ∈ containerSmoothJets N (cube R) a)
    {C : ℝ} (hC : 0 < C) (hb : ∀ j, ‖u j‖ ≤ C) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ CauchySeq (fun j => scalar (u (ν j))) := by
  classical
  have hd : NeZero (coordinateCount N) := ⟨by simp [coordinateCount, Direction]; omega⟩
  let := hd
  simp only [containerSmoothJets, mem_ofPred_eq] at hu
  choose f hfd hfc hfs hsym hf hg he using hu
  let F : ℕ → (Fin (coordinateCount N) → ℝ) → ℂ := fun j x => f j (coordinateEquiv N x)
  have hF (j : ℕ) : MemLp (F j) 2 (standardLaw _) :=
    (hf j).comp_measurePreserving (coordinateEquiv_standard N)
  have hFd (j : ℕ) : ContDiff ℝ ∞ (F j) := (hfd j).comp (coordinateEquiv N).contDiff
  have hFs (j : ℕ) : support (F j) ⊆ realScaledCube (coordinateCount N) 0 R := by
    intro x hx
    have hx' : coordinateEquiv N x ∈ tsupport (f j) := subset_tsupport _ hx
    have hall := hfs j hx'
    rw [realScaledCube_eq_closedBall _ _ hR, mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hR.le).mpr
    intro i
    have hi := hall.1 (coordinateIndex N i).1 (coordinateIndex N i).2
    change |coordinateEquiv N x (coordinateIndex N i)| < R at hi
    simpa only [coordinateEquiv_apply, Equiv.symm_apply_apply, Real.norm_eq_abs] using hi.le
  have hD (j : ℕ) (i : Fin (coordinateCount N)) :
      complexDerivative (F j) i =
        (fun x => ambientDerivative N (f j) (coordinateIndex N i) (coordinateEquiv N x)) :=
    funext (coordinate_complexDerivative N (f j) (hfd j) i)
  have hFg (j : ℕ) (i : Fin (coordinateCount N)) :
      MemLp (complexDerivative (F j) i) 2 (standardLaw _) := by
    rw [hD]
    exact (hg j (coordinateIndex N i)).comp_measurePreserving (coordinateEquiv_standard N)
  have hiv (j : ℕ) : (∫ x, ‖F j x‖^2 ∂standardLaw _) = ‖scalar (u j)‖^2 := by
    dsimp only [F]
    rw [(coordinateEquiv_standard N).integral_comp (coordinateEquiv N).toHomeomorph.measurableEmbedding
      (fun X => ‖f j X‖^2)]
    rw [← norm_sq_toLp (hf j), he j]
    rfl
  have hig (j : ℕ) (i : Fin (coordinateCount N)) :
      (∫ x, ‖complexDerivative (F j) i x‖^2 ∂standardLaw _) =
        ‖gradient (u j) (coordinateIndex N i)‖^2 := by
    simp_rw [hD]
    rw [(coordinateEquiv_standard N).integral_comp (coordinateEquiv N).toHomeomorph.measurableEmbedding
      (fun X => ‖ambientDerivative N (f j) (coordinateIndex N i) X‖^2)]
    rw [← norm_sq_toLp (hg j (coordinateIndex N i)), he j]
    rfl
  have hbound (j : ℕ) : (∫ x, ‖F j x‖^2 ∂standardLaw _) +
      (∑ i, ∫ x, ‖complexDerivative (F j) i x‖^2 ∂standardLaw _) ≤ C^2 := by
    simp_rw [hiv, hig]
    rw [(coordinateIndex N).sum_comp (fun p => ‖gradient (u j) p‖^2)]
    change ‖scalar (u j)‖^2 + kinetic (u j) ≤ C^2
    rw [← jetNorm (H := ContainerL2 N) (ι := Direction N)]
    exact (sq_le_sq₀ (norm_nonneg _) hC.le).mpr (hb j)
  obtain ⟨ν, hν, hc⟩ := complex_cube_subsequence hR F hFd hFs hF hFg (sq_pos_of_pos hC) hbound
  refine ⟨ν, hν, ?_⟩
  have ht (j : ℕ) :
      Lp.compMeasurePreserving (coordinateEquiv N) (coordinateEquiv_standard N) (scalar (u j)) =
        (hF j).toLp (F j) := by
    rw [he j]
    rfl
  have hcc : CauchySeq (fun j =>
      Lp.compMeasurePreserving (coordinateEquiv N) (coordinateEquiv_standard N) (scalar (u (ν j)))) := by
    simpa only [ht] using hc
  apply (Lp.isometry_compMeasurePreserving (E := ℂ) (p := 2)
    (coordinateEquiv_standard N)).isUniformInducing.cauchy_map_iff.mp
  simpa only [CauchySeq, Filter.map_map, Function.comp_def] using hcc

end SFLean.Full.W.OPW020
