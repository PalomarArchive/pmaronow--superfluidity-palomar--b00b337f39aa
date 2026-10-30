module

public import SFLean.W.THW018.ScalarCore
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW018
open SFLean.Full.Thermal.Energy

theorem containerLaw_locallyFinite (U : Set Point) (j : ℕ) :
    IsFiniteMeasureOnCompacts (configLaw (.container U) j) := by
  dsimp [configLaw, pointLaw, euclideanLaw, realLaw]
  infer_instance

theorem compact_smooth_derivative_memLp (U : Set Point) (j : ℕ)
    {f : Config j → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hc : HasCompactSupport f) (p : Direction j) :
    MemLp (derivative j f p) 2 (configLaw (.container U) j) := by
  letI := containerLaw_locallyFinite U j
  have hd : Continuous (derivative j f p) := by
    exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  exact hd.memLp_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) _)

theorem compact_smooth_mem_scalarCore (U : Set Point) (r : ℝ) (j : ℕ)
    {f : Config j → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ allowed (.container U) r j univ)
    (hLp : MemLp f 2 (configLaw (.container U) j)) :
    hLp.toLp f ∈ scalarCoreSubmodule (.container U) r j false := by
  letI := containerLaw_locallyFinite U j
  let hd := compact_smooth_derivative_memLp U j hf hc
  exact ⟨(hLp.toLp f, fun p => (hd p).toLp _),
    ⟨f, hf, trivial, hc, hs, by simp, hLp, hd, rfl⟩, rfl⟩

theorem container_labelled_density (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) {f : Scalar (.container U) j}
    (hf : ∀ᵐ X ∂configLaw (.container U) j,
      X ∉ allowed (.container U) r j univ → f X = 0) :
    f ∈ scalarCarrier (.container U) r j false := by
  letI := containerLaw_locallyFinite U j
  rw [← mem_carrierSubmodule]
  change f ∈ (scalarCoreSubmodule (.container U) r j false).topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro h hh
  have hz : ∀ᵐ X ∂configLaw (.container U) j,
      X ∈ allowed (.container U) r j univ → h X = 0 := by
    apply (allowed_isOpen (.container U) hg r j).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp h).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    intro g hgs hgc hgsupp
    have hcs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun X => (g X : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hgs
    have hcc : HasCompactSupport (fun X => (g X : ℂ)) := hgc.comp_left (g := Complex.ofReal) rfl
    have hct : tsupport (fun X => (g X : ℂ)) ⊆ allowed (.container U) r j univ :=
      (tsupport_comp_subset (g := (fun x : ℝ => (x : ℂ))) rfl g).trans hgsupp
    let hm := hcs.continuous.memLp_of_hasCompactSupport
      (μ := configLaw (.container U) j) (p := 2) hcc
    have hc : hm.toLp _ ∈ scalarCoreSubmodule (.container U) r j false :=
      compact_smooth_mem_scalarCore U r j hcs hcc hct hm
    have hi := (Submodule.mem_orthogonal _ _).mp hh _ hc
    rw [L2.inner_def] at hi
    convert hi using 1
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with X hX
    rw [hX]
    simp [RCLike.inner_apply, smul_eq_mul, mul_comm]
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hf, hz] with X hF hH
  by_cases hX : X ∈ allowed (.container U) r j univ
  · simp [hH hX]
  · simp [hF hX]

end SFLean.Full.W.THW018
