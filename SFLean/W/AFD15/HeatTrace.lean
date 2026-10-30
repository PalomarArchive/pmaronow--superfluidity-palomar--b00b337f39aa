module

public import SFLean.Full.Contrib.AFD15.FiniteTrace
public import SFLean.W.MGX030.Compression
public import SFLean.W.THW020.Hilbert
public import SFLean.W.THX005.FormEnergy

@[expose] public section

noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD15
open SFLean.Full.Thermal.Energy

theorem native_finite_heat_trace
    {g : Geometry} {r : ℝ} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) (T : ℝ) (hT : 0 < T)
    {n : ℕ} (v : Fin n → Jet g j)
    (hv : ∀ i, v i ∈ formDomain g r j univ true)
    (ho : Orthonormal ℂ (fun i => (v i).1)) :
    (∑ i, ENNReal.ofReal (Real.exp (-fieldEnergy W (v i) / T))) ≤
      ∑' k, heatWeight T (spectralLevel g r j W k) := by
  let e := THW020.hilbertJetEquiv g j
  let D := THW005.domainSubmodule g r j univ true
  let Q := D.comap e.toLinearMap
  let u : Fin n → Q := fun i => ⟨e.symm (v i), by
    change e (e.symm (v i)) ∈ formDomain g r j univ true
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hv i⟩
  let b := fun x y => formPair W (e x) (e y)
  let f := fun x => fieldEnergy W (e x)
  have hb : SFLean.Full.Operators.FormPairLaws (Q : Set _) b f := by
    refine ⟨fun x _ => THW005.formPair_self W (e x), ?_, ?_, ?_⟩
    · intro x _ y _
      exact (THX005.formPair_conj W (e y) (e x)).symm
    · intro x _ y _ z _
      dsimp only [b]
      rw [map_add]
      exact THW005.formPair_add_right hW _ _ _
    · intro c x _ y _
      dsimp only [b]
      rw [map_smul]
      exact THW005.formPair_smul_right W c _ _
  have hu (i : Fin n) : e (u i) = v i := e.apply_symm_apply _
  have hou : Orthonormal ℂ (fun i =>
      SFLean.Full.Operators.scalar (u i : THW020.HilbertJet g j)) := by
    have he (i : Fin n) :
        SFLean.Full.Operators.scalar (u i : THW020.HilbertJet g j) = (v i).1 :=
      congrArg Prod.fst (hu i)
    simpa only [he] using ho
  let J : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] Jet g j :=
    e.toLinearMap.comp (Q.subtype.comp (MGX030.combinationMap Q u))
  let A := MGX030.compressionMap Q hb u
  have hJ (x : EuclideanSpace ℂ (Fin n)) : J x ∈ D :=
    (MGX030.combinationMap Q u x).property
  have hs (x : EuclideanSpace ℂ (Fin n)) : ‖(J x).1‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖SFLean.Full.Operators.scalar
      (↑(∑ i, x i • u i) : THW020.HilbertJet g j)‖ ^ 2 = ‖x‖ ^ 2
    rw [SFLean.Full.Operators.Fix.Reuse.OPW064.norm_combination Q u (fun i => x i) hou]
    exact (PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℂ) x).symm
  have hq (x : EuclideanSpace ℂ (Fin n)) :
      fieldEnergy W (J x) = (inner ℂ x (A x)).re := by
    rw [MGX030.compressionMap_inner,
      hb.1 _ (MGX030.combinationMap Q u x).property, Complex.ofReal_re]
    rfl
  have hA := MGX030.compressionMap_symmetric Q hb u
  let B := (hA.eigenvectorBasis finrank_euclideanSpace_fin).reindex Fin.revPerm
  let a : Fin n → ℝ := fun i => hA.eigenvalues finrank_euclideanSpace_fin i.rev
  have ha : Monotone a := by
    intro i k hik
    exact hA.eigenvalues_antitone finrank_euclideanSpace_fin (Fin.rev_le_rev.mpr hik)
  have he : ∀ i, A (B i) = (a i : ℂ) • B i := by
    intro i
    dsimp only [B, a]
    rw [OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
    exact hA.apply_eigenvectorBasis finrank_euclideanSpace_fin i.rev
  have h := MGX030.finite_compression_heat_le
    (LinearMap.fst ℂ (Scalar g j) (Direction j → Scalar g j)) D (fieldEnergy W)
    J hJ hs A hq B (EuclideanSpace.basisFun (Fin n) ℂ) a ha he T hT
  have hleft (i : Fin n) : J (EuclideanSpace.basisFun (Fin n) ℂ i) = v i := by
    dsimp only [J, LinearMap.comp_apply, Submodule.subtype_apply]
    rw [MGX030.combinationMap_basis]
    exact hu i
  simp_rw [hleft] at h
  refine h.trans_eq ?_
  apply tsum_congr
  intro k
  change SFLean.Full.Operators.heatWeight T⁻¹ (spectralLevel g r j W k) =
    heatWeight T (spectralLevel g r j W k)
  unfold SFLean.Full.Operators.heatWeight heatWeight
  split_ifs <;> try rfl
  congr 2
  ring

theorem FiniteFormHeatTraceStatement_holds :
    SFLean.Full.Contrib.AFD15.FiniteFormHeatTraceStatement := by
  classical
  intro q _ j hj W hW I _ v hv ho
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have h := native_finite_heat_trace hW q.T.val q.T.property
    (fun i => v (e i)) (fun i => hv (e i)) (ho.comp e e.injective)
  rw [e.sum_comp (fun i => ENNReal.ofReal (Real.exp (-fieldEnergy W (v i) / q.T.val)))] at h
  simpa only [partition, ite_eq_right (Nat.ne_of_gt hj),
    show (SFLean.Full.Contrib.AFD.energy q).T = q.T.val from rfl] using h

end SFLean.Full.W.AFD15
