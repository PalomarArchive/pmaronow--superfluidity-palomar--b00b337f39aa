module

public import SFLean.W.THW019.FormLinearity
public import SFLean.Full.Thermal.Energy.AnalyticLeaves
public import OAI.Analysis.HardSphere.Fourier.FreeCompactForm

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.THW019

open SFLean.Full.Thermal.Energy

theorem donor_domain_subset_free (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ) :
    OAI.HardSphere.dirichletDomain j L r ⊆ OAI.HardSphere.dirichletDomain j L (-1) := by
  apply closure_mono
  rintro _ ⟨f, rfl⟩
  let h : OAI.HardSphere.SmoothTest j L (-1) :=
    { f with
      support_allowed := by
        rw [OAI.HardSphere.allowed_of_neg j L (by norm_num : (-1 : ℝ) < 0)]
        exact subset_univ _ }
  exact ⟨h, rfl⟩

theorem donor_form_ball_compact (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ) :
    IsCompact (closure (Prod.fst ''
      {u : OAI.HardSphere.Jet j L | u ∈ OAI.HardSphere.dirichletDomain j L r ∧
        ‖u.1‖ ^ 2 + OAI.HardSphere.energy u ≤ 1})) := by
  have hcompact := (OAI.HardSphere.free_scalarEmbedding_compact j L).isCompact_closure_image_closedBall
    (1 : ℝ)
  apply hcompact.closure_of_subset
  rintro _ ⟨u, ⟨hu, hbound⟩, rfl⟩
  let v : OAI.HardSphere.hilbertDomain j L (-1) :=
    ⟨(OAI.HardSphere.hilbertJetEquiv j L).symm u, by
      change OAI.HardSphere.hilbertJetEquiv j L
        ((OAI.HardSphere.hilbertJetEquiv j L).symm u) ∈
          OAI.HardSphere.dirichletSubmodule j L (-1)
      simpa only [ContinuousLinearEquiv.apply_symm_apply,
        OAI.HardSphere.mem_dirichletSubmodule] using donor_domain_subset_free j L r hu⟩
  have hnorm : ‖v‖ ^ 2 = ‖u.1‖ ^ 2 + OAI.HardSphere.energy u := by
    change ‖(OAI.HardSphere.hilbertJetEquiv j L).symm u‖ ^ 2 = _
    rw [OAI.HardSphere.hilbertJet_norm_sq]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  apply subset_closure
  refine ⟨v, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg v]
  · change ((OAI.HardSphere.hilbertJetEquiv j L).symm u).ofLp none = u.1
    exact congrArg Prod.fst ((OAI.HardSphere.hilbertJetEquiv j L).apply_symm_apply u)

theorem torus_compactEmbedding_of_identification
    (hidentification : TorusJetIdentificationStatement)
    (L : OAI.HardSphere.Length) (r : ℝ) (j : ℕ) (b : Bool) :
    IsCompact (closure (Prod.fst ''
      {u : Jet (.torus L) j | u ∈ formDomain (.torus L) r j univ b ∧
        ‖u.1‖ ^ 2 + kinetic u ≤ 1})) := by
  obtain ⟨U, J, hJ, hdomain⟩ := hidentification L r j
  have hcompact := (donor_form_ball_compact j L r).image U.symm.continuous
  apply hcompact.closure_of_subset
  rintro _ ⟨u, ⟨hu, hbound⟩, rfl⟩
  refine ⟨U u.1, ?_, U.symm_apply_apply u.1⟩
  apply subset_closure
  refine ⟨J u, ⟨?_, ?_⟩, (hJ u).1⟩
  · exact (hdomain u).mp (formDomain_subset_labelled (.torus L) r j univ b hu)
  · rw [(hJ u).1, (hJ u).2, U.norm_map]
    exact hbound

end SFLean.Full.W.THW019
