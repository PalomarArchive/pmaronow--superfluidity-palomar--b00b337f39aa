module

public import SFLean.W.THW018.TorusBasic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW018
open SFLean.Full.Thermal.Energy

theorem torus_algebra_memLp (L : OAI.HardSphere.Length) (j : ℕ)
    (s : OAI.HardSphere.smoothAlgebra j L) : MemLp s.val 2 (torusQuotientLaw L j) := by
  letI := torusQuotient_finite L j
  exact s.val.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem torus_algebra_dense (L : OAI.HardSphere.Length) (j : ℕ) :
    DenseRange (fun s : OAI.HardSphere.smoothAlgebra j L =>
      (torus_algebra_memLp L j s).toLp s.val) := by
  letI := torusQuotient_finite L j
  letI : BorelSpace (OAI.HardSphere.Torus L) := Pi.borelSpace
  letI : BorelSpace (OAI.HardSphere.Configuration j L) := Pi.borelSpace
  change DenseRange (fun s : OAI.HardSphere.smoothAlgebra j L =>
    ContinuousMap.toLp 2 (torusQuotientLaw L j) ℂ s.val)
  exact (ContinuousMap.toLp_denseRange ℂ (torusQuotientLaw L j) ℂ (by norm_num)).comp
    (OAI.HardSphere.smoothAlgebra_dense j L).denseRange_val
    (ContinuousMap.toLp 2 (torusQuotientLaw L j) ℂ).continuous

theorem torus_cutoff_inner_zero (L : OAI.HardSphere.Length) (r : ℝ) (j : ℕ)
    {h : Lp ℂ 2 (torusQuotientLaw L j)}
    (hh : torusPullback L j h ∈ (scalarCoreSubmodule (.torus L) r j false)ᗮ)
    (m : OAI.HardSphere.SmoothMultiplier j L)
    (hs : tsupport m.toFun ⊆ OAI.HardSphere.allowed j L r) :
    ∀ s : Lp ℂ 2 (torusQuotientLaw L j),
      inner ℂ (OAI.L2Multiplier.clm m.toFun
        ((OAI.HardSphere.continuous_of_continuous_lift m.smooth.continuous).memLp_top_of_hasCompactSupport
           (HasCompactSupport.of_compactSpace _) (torusQuotientLaw L j)) s) h = 0 := by
  letI := torusQuotient_finite L j
  have hm : MemLp m.toFun ∞ (torusQuotientLaw L j) :=
    (OAI.HardSphere.continuous_of_continuous_lift m.smooth.continuous).memLp_of_hasCompactSupport
       (HasCompactSupport.of_compactSpace _)
  intro s
  refine (torus_algebra_dense L j).induction_on s
    (isClosed_eq ((OAI.L2Multiplier.clm m.toFun hm).continuous.inner continuous_const)
      continuous_const) ?_
  intro a
  let F := m.toFun * a.val
  have hFs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun X : Config j => F (OAI.HardSphere.project j L X)) := m.smooth.mul a.property
  have hFc : Continuous F := OAI.HardSphere.continuous_of_continuous_lift hFs.continuous
  have hFLp : MemLp F 2 (torusQuotientLaw L j) :=
    hFc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFsupport : tsupport F ⊆ OAI.HardSphere.allowed j L r :=
    tsupport_mul_subset_left.trans hs
  have hc := torus_smooth_mem_scalarCore L r j F hFs hFsupport hFLp
  have hz := (Submodule.mem_orthogonal _ _).mp hh _ hc
  rw [(torusPullback L j).inner_map_map] at hz
  have he : OAI.L2Multiplier.clm m.toFun hm ((torus_algebra_memLp L j a).toLp a.val) =
      hFLp.toLp F := by
    apply Lp.ext
    filter_upwards [OAI.L2Multiplier.coe_clm m.toFun hm
      ((torus_algebra_memLp L j a).toLp a.val),
      (torus_algebra_memLp L j a).coeFn_toLp, hFLp.coeFn_toLp] with X h1 h2 h3
    rw [h1, h2, h3]
    rfl
  rw [he]
  exact hz

theorem torus_orthogonal_vanish (L : OAI.HardSphere.Length) (r : ℝ) (j : ℕ)
    {h : Scalar (.torus L) j}
    (hh : h ∈ (scalarCoreSubmodule (.torus L) r j false)ᗮ) :
    ∀ᵐ X ∂configLaw (.torus L) j, X ∈ allowed (.torus L) r j univ → h X = 0 := by
  letI := torusQuotient_finite L j
  obtain ⟨hq, heq⟩ := torusPullback_surjective L j h
  have hhq : torusPullback L j hq ∈ (scalarCoreSubmodule (.torus L) r j false)ᗮ := by
    rw [heq]
    exact hh
  obtain ⟨K, hKclosed, hKA, hKU, -⟩ :=
    (OAI.HardSphere.isOpen_allowed j L r).exists_iUnion_isClosed
  have hzK (n : ℕ) : ∀ᵐ X ∂torusQuotientLaw L j, X ∈ K n → hq X = 0 := by
    obtain ⟨m, hm1, hmsupp⟩ := OAI.HardSphere.exists_smooth_cutoff j L (hKclosed n)
      (OAI.HardSphere.isOpen_allowed j L r) (hKA n)
    have hm : MemLp m.toFun ∞ (torusQuotientLaw L j) :=
      (OAI.HardSphere.continuous_of_continuous_lift m.smooth.continuous).memLp_of_hasCompactSupport
         (HasCompactSupport.of_compactSpace _)
    let v := OAI.L2Multiplier.clm (fun X => star (m.toFun X)) hm.star hq
    have hv : v = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      have hz := torus_cutoff_inner_zero L r j hhq m hmsupp v
      have hz' : inner ℂ hq (OAI.L2Multiplier.clm m.toFun hm v) = 0 :=
        inner_eq_zero_symm.mp hz
      rw [OAI.L2Multiplier.inner_clm_right] at hz'
      exact hz'
    filter_upwards [OAI.L2Multiplier.coe_clm (fun X => star (m.toFun X)) hm.star hq,
      Lp.coeFn_zero ℂ 2 (torusQuotientLaw L j)] with X hX h0
    intro hXK
    change v X = _ at hX
    rw [hv, h0] at hX
    simpa [hm1 hXK] using hX.symm
  have hzq : ∀ᵐ X ∂torusQuotientLaw L j,
      X ∈ OAI.HardSphere.allowed j L r → hq X = 0 := by
    filter_upwards [ae_all_iff.mpr hzK] with X hX
    intro hXA
    rw [← hKU, mem_iUnion] at hXA
    obtain ⟨n, hn⟩ := hXA
    exact hX n hn
  have hzr := (torus_project_measurePreserving L j).quasiMeasurePreserving.ae hzq
  have hpa := Lp.coeFn_compMeasurePreserving hq (torus_project_measurePreserving L j)
  change torusPullback L j hq =ᵐ[configLaw (.torus L) j] _ at hpa
  rw [heq] at hpa
  filter_upwards [hzr, hpa] with X hX hY
  intro hXA
  exact hY.trans (hX ((torus_allowed_project L r j X).mp hXA))

theorem torus_labelled_density (L : OAI.HardSphere.Length) (r : ℝ) (j : ℕ)
    {f : Scalar (.torus L) j}
    (hf : ∀ᵐ X ∂configLaw (.torus L) j, X ∉ allowed (.torus L) r j univ → f X = 0) :
    f ∈ scalarCarrier (.torus L) r j false := by
  rw [← mem_carrierSubmodule]
  change f ∈ (scalarCoreSubmodule (.torus L) r j false).topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro h hh
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hf, torus_orthogonal_vanish L r j hh] with X hF hH
  by_cases hX : X ∈ allowed (.torus L) r j univ
  · simp [hH hX]
  · simp [hF hX]

end SFLean.Full.W.THW018
