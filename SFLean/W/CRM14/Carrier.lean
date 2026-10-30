module

public import SFLean.W.CRM14.HalfSquare
public import SFLean.W.THW018.ContainerDensity
public import SFLean.W.THW018.Symmetry

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CRM14
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CRM
open SFLean.Full.W.THW018

theorem oldPermute_cons (n : ℕ) (π : Equiv.Perm (Fin n)) (X : Config (n+1)) :
    oldPermute n π X = Fin.cons (X 0) (fun i => Fin.tail X (π i)) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [oldPermute, SFLean.Full.W.ARM.fixZero_zero]
  · simp [oldPermute, SFLean.Full.W.ARM.fixZero_succ, Fin.tail]

theorem toStart_allowed (U : Set Point) (r : ℝ) (j : ℕ) (X : Config j) :
    SFLean.Full.Contrib.ARM.toStart X ∈ SFLean.Full.Thermal.Slab.allowed
      (pathGeometry (.container U)) j r ↔ X ∈ allowed (.container U) r j univ := by
  have hd (i k : Fin j) :
      dist (SFLean.Full.Contrib.ARM.toStart X i) (SFLean.Full.Contrib.ARM.toStart X k) =
        distance (.container U) (X i) (X k) := by
    simp only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]
    rfl
  simp only [dist_eq_norm] at hd
  simp only [SFLean.Full.Thermal.Slab.allowed, SFLean.Full.Thermal.Slab.physicalRegion,
    SFLean.Full.Thermal.Slab.distance, pathGeometry, allowed, physicalRegion,
    mem_ofPred_eq, mem_inter_iff, mem_univ, and_true, hd]
  rfl

theorem nativeKernel_zero_outside (U : Set Point) (r : ℝ) (j : ℕ) (t : ℝ)
    (X Y : Config j) (hY : Y ∉ allowed (.container U) r j univ) :
    nativeKernel U r j t X Y = 0 := by
  exact congrArg ENNReal.toReal (SFLean.Full.W.F2SAN006.labelled_zero_right
    (pathGeometry (.container U)) j r t
    (SFLean.Full.Contrib.ARM.toStart X) (SFLean.Full.Contrib.ARM.toStart Y)
    (fun h => hY ((toStart_allowed U r j Y).mp h)))

theorem oldRow_supported (hb : NativeKernelBoundsStatement) (U : Set Point)
    (hU : geometryValid (.container U)) (r : ℝ) (n : ℕ) (t : ℝ)
    (hr : 0 < r) (ht : 0 < t) (X : Config (n+1)) :
    ∀ᵐ Y ∂configLaw (.container U) (n+1),
      Y ∉ allowed (.container U) r (n+1) univ → oldRow hb U hU r n t hr ht X Y = 0 := by
  filter_upwards [oldRow_ae hb U hU r n t hr ht X] with Y hY
  intro hout
  rw [hY]
  have hz (π : Equiv.Perm (Fin n)) :
      nativeKernel U r (n+1) t X (oldPermute n π Y) = 0 :=
    nativeKernel_zero_outside U r (n+1) t X _
      (fun h => hout ((allowed_reindex (.container U) r (n+1)
        (SFLean.Full.W.ARM.fixZero n π) Y).mp h))
  simp only [oldKernel, hz, Finset.sum_const_zero, mul_zero, Complex.ofReal_zero]

theorem oldRow_invariant (hb : NativeKernelBoundsStatement) (U : Set Point)
    (hU : geometryValid (.container U)) (r : ℝ) (n : ℕ) (t : ℝ)
    (hr : 0 < r) (ht : 0 < t) (X : Config (n+1)) (π : Equiv.Perm (Fin n)) :
    (fun Y => oldRow hb U hU r n t hr ht X (oldPermute n π Y))
      =ᵐ[configLaw (.container U) (n+1)] oldRow hb U hU r n t hr ht X := by
  have h := (oldPermute_preserving (.container U) n π).quasiMeasurePreserving.ae_eq_comp
    (oldRow_ae hb U hU r n t hr ht X)
  filter_upwards [h, oldRow_ae hb U hU r n t hr ht X] with Y h1 h2
  exact h1.trans ((congrArg Complex.ofReal (oldKernel_invariant U r n t X Y π)).trans h2.symm)

def oldAverage (g : Geometry) (n : ℕ) : Scalar g (n+1) →L[ℂ] Scalar g (n+1) :=
  (n.factorial : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin n),
    (reindexScalar g (n+1) (SFLean.Full.W.ARM.fixZero n π)).toContinuousLinearMap

theorem oldAverage_apply (g : Geometry) (n : ℕ) (f : Scalar g (n+1)) :
    oldAverage g n f = (n.factorial : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin n),
      reindexScalar g (n+1) (SFLean.Full.W.ARM.fixZero n π) f := by
  simp [oldAverage]

theorem oldAverage_ae (g : Geometry) (n : ℕ) (f : Scalar g (n+1)) :
    oldAverage g n f =ᵐ[configLaw g (n+1)] fun Y =>
      (n.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n), f (oldPermute n π Y) := by
  rw [oldAverage_apply]
  filter_upwards [Lp.coeFn_smul (n.factorial : ℂ)⁻¹
      (∑ π : Equiv.Perm (Fin n), reindexScalar g (n+1) (SFLean.Full.W.ARM.fixZero n π) f),
    Lp.coeFn_fun_finsetSum Finset.univ
      (fun π => reindexScalar g (n+1) (SFLean.Full.W.ARM.fixZero n π) f),
    ae_all_iff.mpr (fun π => reindexScalar_ae g (n+1) (SFLean.Full.W.ARM.fixZero n π) f)]
    with Y hs hsum hπ
  rw [hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  congr 1
  exact Finset.sum_congr rfl fun π _ => hπ π

theorem oldAverage_invariant (g : Geometry) (n : ℕ) (f : Scalar g (n+1))
    (π : Equiv.Perm (Fin n)) :
    (fun Y => oldAverage g n f (oldPermute n π Y)) =ᵐ[configLaw g (n+1)] oldAverage g n f := by
  have hp := (oldPermute_preserving g n π).quasiMeasurePreserving.ae_eq_comp (oldAverage_ae g n f)
  filter_upwards [hp, oldAverage_ae g n f] with Y h1 h2
  dsimp only [Function.comp_def] at h1
  rw [h1, h2]
  congr 1
  simp only [oldPermute_mul]
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun σ => f (oldPermute n σ Y))

theorem oldAverage_fixed (g : Geometry) (n : ℕ) (f : Scalar g (n+1))
    (hf : ∀ π : Equiv.Perm (Fin n),
      (fun Y => f (oldPermute n π Y)) =ᵐ[configLaw g (n+1)] f) : oldAverage g n f = f := by
  rw [oldAverage_apply]
  have he (π : Equiv.Perm (Fin n)) :
      reindexScalar g (n+1) (SFLean.Full.W.ARM.fixZero n π) f = f :=
    Lp.ext ((reindexScalar_ae g (n+1) _ f).trans (hf π))
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

theorem reindex_container_core (U : Set Point) (r : ℝ) (j : ℕ)
    (π : Equiv.Perm (Fin j)) {f : Scalar (.container U) j}
    (hf : f ∈ scalarCoreSubmodule (.container U) r j false) :
    reindexScalar (.container U) j π f ∈ scalarCoreSubmodule (.container U) r j false := by
  rcases hf with ⟨u, ⟨f, hs, _, hc, ht, _, hm, hd, rfl⟩, rfl⟩
  let F := f ∘ OAI.HardSphere.permuteLift π
  have hFs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) F :=
    hs.comp (OAI.HardSphere.permuteLift π).contDiff
  have hFc : HasCompactSupport F :=
    hc.comp_isClosedEmbedding (OAI.HardSphere.permuteLift π).toHomeomorph.isClosedEmbedding
  have hFm : MemLp F 2 (configLaw (.container U) j) :=
    hm.comp_measurePreserving (reindex_measurePreserving (.container U) j π)
  have hFd (p : Direction j) : MemLp (derivative j F p) 2 (configLaw (.container U) j) := by
    rw [derivative_reindex j (hs.differentiable (by simp)) π p]
    exact (hd (π.symm p.1, p.2)).comp_measurePreserving
      (reindex_measurePreserving (.container U) j π)
  have hFt : tsupport F ⊆ allowed (.container U) r j univ := fun X hX =>
    (allowed_reindex (.container U) r j π X).mp
      (ht (tsupport_comp_subset_preimage f (OAI.HardSphere.permuteLift π).continuous hX))
  refine ⟨(hFm.toLp F, fun p => (hFd p).toLp _),
    ⟨F, hFs, trivial, hFc, hFt, by simp, hFm, hFd, rfl⟩, ?_⟩
  rfl

theorem oldAverage_core (U : Set Point) (r : ℝ) (n : ℕ) {f : Scalar (.container U) (n+1)}
    (hf : f ∈ Prod.fst '' smoothCore (.container U) r (n+1) univ false) :
    oldAverage (.container U) n f ∈ Prod.fst '' distinguishedDomain (.container U) r n := by
  have hc : oldAverage (.container U) n f ∈ scalarCoreSubmodule (.container U) r (n+1) false := by
    rw [oldAverage_apply]
    exact (scalarCoreSubmodule (.container U) r (n+1) false).smul_mem _
      (Submodule.sum_mem _ (fun π _ => reindex_container_core U r (n+1) _ hf))
  rcases hc with ⟨u, hu, he⟩
  refine ⟨u, ⟨subset_closure hu, ?_⟩, he⟩
  intro π
  have h := oldAverage_invariant (.container U) n f π
  rw [← he] at h
  simpa only [LinearMap.fst_apply, oldPermute_cons] using h

theorem old_invariant_density (U : Set Point) (hU : geometryValid (.container U))
    (r : ℝ) (n : ℕ) {f : Scalar (.container U) (n+1)}
    (hf : ∀ᵐ X ∂configLaw (.container U) (n+1),
      X ∉ allowed (.container U) r (n+1) univ → f X = 0)
    (hs : ∀ π : Equiv.Perm (Fin n),
      (fun Y => f (oldPermute n π Y)) =ᵐ[configLaw (.container U) (n+1)] f) :
    f ∈ closure (Prod.fst '' distinguishedDomain (.container U) r n) := by
  have hlabel := container_labelled_density U hU r (n+1) hf
  rw [scalarCarrier_eq_smooth_closure] at hlabel
  have h := map_mem_closure (oldAverage (.container U) n).continuous hlabel
    (fun f hf => oldAverage_core U r n hf)
  rwa [oldAverage_fixed (.container U) n f hs] at h

theorem oldRow_mem_carrier (hb : NativeKernelBoundsStatement) (U : Set Point)
    (hU : geometryValid (.container U)) (r : ℝ) (n : ℕ) (t : ℝ)
    (hr : 0 < r) (ht : 0 < t) (X : Config (n+1)) :
    oldRow hb U hU r n t hr ht X ∈ closure (Prod.fst '' distinguishedDomain (.container U) r n) :=
  old_invariant_density U hU r n (oldRow_supported hb U hU r n t hr ht X)
    (oldRow_invariant hb U hU r n t hr ht X)

end SFLean.Full.W.CRM14
