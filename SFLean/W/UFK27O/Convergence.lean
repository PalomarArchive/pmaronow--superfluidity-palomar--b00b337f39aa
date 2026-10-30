module

public import SFLean.W.UFK27O.InnerLaplace
public import SFLean.W.UFK27S.KernelConvergence

@[expose] public section

/-! Weak convergence of the inner Laplace vectors and a weak bounded-lift lemma. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK27O

open Operators Contrib.BHYP Contrib.HFKA

/-- A bounded family whose images converge weakly has a bounded preimage of the limit. -/
theorem exists_bounded_lift_of_weak_tendsto {E F α : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]
    [CompleteSpace E] [CompleteSpace F]
    {l : Filter α} [l.NeBot] (A : E →L[ℂ] F) (f : α → E)
    {C : ℝ} (hb : ∀ i, ‖f i‖ ≤ C) {u : F}
    (hu : ∀ v : F, Tendsto (fun i => inner ℂ (A (f i)) v) l (𝓝 (inner ℂ u v))) :
    ∃ x : E, ‖x‖ ≤ C ∧ A x = u := by
  let φ : α → WeakDual ℂ E := fun i => (InnerProductSpace.toDual ℂ E (f i)).toWeakDual
  have hφ : ∀ i, φ i ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C := by
    intro i
    simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, φ,
      StrongDual.toStrongDual_toWeakDual, (InnerProductSpace.toDual ℂ E).norm_map] using hb i
  obtain ⟨ψ, hψ, hcluster⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℂ E) C).exists_mapClusterPt
      (show Filter.map φ l ≤ 𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C) from
        Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall hφ)))
  let x : E := (InnerProductSpace.toDual ℂ E).symm ψ.toStrongDual
  refine ⟨x, ?_, ?_⟩
  · change ‖(InnerProductSpace.toDual ℂ E).symm ψ.toStrongDual‖ ≤ C
    simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      (InnerProductSpace.toDual ℂ E).symm.norm_map] using hψ
  · apply ext_inner_right ℂ
    intro v
    have hv : Tendsto (fun d : WeakDual ℂ E => d (A.adjoint v))
        (Filter.map φ l) (𝓝 (inner ℂ u v)) := by
      rw [tendsto_map'_iff]
      have h := hu v
      simpa only [Function.comp_def, φ, StrongDual.toWeakDual_apply,
        InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_right] using h
    have hct := hcluster.map (WeakDual.eval_continuous (A.adjoint v)).continuousAt hv
    have he : ψ (A.adjoint v) = inner ℂ u v := eq_of_nhds_neBot hct
    simpa only [x, ← WeakDual.toStrongDual_apply, ← InnerProductSpace.toDual_symm_apply,
      ContinuousLinearMap.adjoint_inner_right] using he

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

/-- Weighted-core lift from weak convergence of the scalars. -/
theorem lift_of_scalar_weak_tendsto (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (g : PeriodicL2 ι L)
    (u : ℕ → FormJet (PeriodicL2 ι L) ι)
    (hu : ∀ n, u n ∈ W.HFKA06.weightedCore ι L κ G)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ n, ‖u n‖ ^ 2 ≤ B)
    (ht : ∀ v : PeriodicL2 ι L,
      Tendsto (fun n => inner ℂ v (scalar (u n))) atTop (𝓝 (inner ℂ v g))) :
    ∃ w : W.HFKA06.weightedCore ι L κ G,
      scalar (w : FormJet (PeriodicL2 ι L) ι) = g ∧ ‖w‖ ^ 2 ≤ B := by
  let := W.HFKA06.weightedCore_complete ι L κ hκ G
  let v (n : ℕ) : W.HFKA06.weightedCore ι L κ G := ⟨u n, hu n⟩
  let J : W.HFKA06.weightedCore ι L κ G →L[ℂ] PeriodicL2 ι L :=
    (physicalSpace (periodicFormDomain ι L G)).subtypeL.comp
      (W.HFKA06.formEmbedding ι L κ G)
  have hn (n : ℕ) : ‖v n‖ ≤ Real.sqrt B :=
    (Real.le_sqrt (norm_nonneg _) hB).mpr (hb n)
  have hw : ∀ z : PeriodicL2 ι L,
      Tendsto (fun n => inner ℂ (J (v n)) z) atTop (𝓝 (inner ℂ g z)) := by
    intro z
    have h := ((Complex.continuous_conj.tendsto _).comp (ht z))
    simp only [Function.comp_def, inner_conj_symm] at h
    exact h
  obtain ⟨w, hwb, he⟩ := exists_bounded_lift_of_weak_tendsto J v hn hw
  refine ⟨w, he, ?_⟩
  calc
    ‖w‖ ^ 2 ≤ (Real.sqrt B) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hwb
    _ = B := Real.sq_sqrt hB

/-- Inner products with a Laplace vector are time integrals of matrix elements. -/
theorem inner_laplace {S : Submodule ℂ (PeriodicL2 ι L)} [CompleteSpace S]
    (K : ℝ → S →L[ℂ] S) (f : S)
    (hi : IntegrableOn (OAI.HardSphere.laplaceIntegrand K f) (Ioi (0 : ℝ)))
    (v : PeriodicL2 ι L) :
    inner ℂ v (OAI.HardSphere.semigroupLaplace (E := S) K f : PeriodicL2 ι L) =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * inner ℂ v (K t f : PeriodicL2 ι L) := by
  have h1 : (OAI.HardSphere.semigroupLaplace (E := S) K f : PeriodicL2 ι L) =
      ∫ t in Ioi (0 : ℝ), (OAI.HardSphere.laplaceIntegrand (E := S) K f t : PeriodicL2 ι L) := by
    unfold OAI.HardSphere.semigroupLaplace
    exact (S.subtypeₗᵢ.integral_comp_comm _).symm
  have hi' : IntegrableOn
      (fun t => (OAI.HardSphere.laplaceIntegrand (E := S) K f t : PeriodicL2 ι L))
      (Ioi (0 : ℝ)) := S.subtypeL.integrable_comp hi
  have h2 := (innerSL ℂ v).integral_comp_comm hi'
  simp only [innerSL_apply_apply] at h2
  rw [h1, ← h2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : (0 : ℝ) ≤ t := le_of_lt (show (0 : ℝ) < t from ht)
  simp only [OAI.HardSphere.laplaceIntegrand, max_eq_right ht', Submodule.coe_smul_of_tower]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  rfl

end SFLean.Full.W.UFK27O
