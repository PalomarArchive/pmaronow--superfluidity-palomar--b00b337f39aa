module

public import SFLean.Full.Contrib.CRM.Spectral
public import SFLean.W.DEDUP01.Basis
public import SFLean.Full.Normal.TraceComparison

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CRM11
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

def oldScalarSubmodule (g : Geometry) (n : ℕ) : Submodule ℂ (Scalar g (n+1)) :=
  ⨅ π : Equiv.Perm (Fin n), LinearMap.ker
    ((THW018.reindexScalar g (n+1) (SFLean.Full.Normal.fixFirst π)).toLinearMap -
      LinearMap.id)

theorem old_reindex_eq (n : ℕ) (π : Equiv.Perm (Fin n))
    (Y : Config (n+1)) :
    (fun i => Y (SFLean.Full.Normal.fixFirst π i)) =
      Fin.cons (Y 0) (fun i => Fin.tail Y (π i)) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;>
    simp [SFLean.Full.Normal.fixFirst, Fin.tail]

theorem mem_oldScalarSubmodule (g : Geometry) (n : ℕ) (f : Scalar g (n+1)) :
    f ∈ oldScalarSubmodule g n ↔ ∀ π : Equiv.Perm (Fin n),
      (fun Y => f (Fin.cons (Y 0) (fun i => Fin.tail Y (π i))))
        =ᵐ[configLaw g (n+1)] f := by
  simp only [oldScalarSubmodule, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  apply forall_congr'
  intro π
  have h : THW018.reindexScalar g (n+1) (SFLean.Full.Normal.fixFirst π) f
      =ᵐ[configLaw g (n+1)]
        (fun Y => f (Fin.cons (Y 0) (fun i => Fin.tail Y (π i)))) :=
    (THW018.reindexScalar_ae g (n+1) (SFLean.Full.Normal.fixFirst π) f).trans
      (Eventually.of_forall fun Y => congrArg f (old_reindex_eq n π Y))
  constructor
  · intro he
    change THW018.reindexScalar g (n+1) (SFLean.Full.Normal.fixFirst π) f = f at he
    rw [he] at h
    exact h.symm
  · intro he
    exact Lp.ext (h.trans he)

theorem oldScalarSubmodule_closed (g : Geometry) (n : ℕ) :
    IsClosed (oldScalarSubmodule g n : Set (Scalar g (n+1))) := by
  have he : (oldScalarSubmodule g n : Set (Scalar g (n+1))) =
      ⋂ π : Equiv.Perm (Fin n),
        {f | THW018.reindexScalar g (n+1) (SFLean.Full.Normal.fixFirst π) f = f} := by
    ext f
    simp [oldScalarSubmodule, sub_eq_zero]
  rw [he]
  exact isClosed_iInter fun π =>
    isClosed_eq (THW018.reindexScalar g (n+1) (SFLean.Full.Normal.fixFirst π)).continuous
      continuous_id

def distinguishedSubmodule (g : Geometry) (r : ℝ) (n : ℕ) :
    Submodule ℂ (Jet g (n+1)) :=
  THW005.domainSubmodule g r (n+1) univ false ⊓
    (oldScalarSubmodule g n).comap
      (LinearMap.fst ℂ (Scalar g (n+1)) (Direction (n+1) → Scalar g (n+1)))

theorem mem_distinguishedSubmodule (g : Geometry) (r : ℝ) (n : ℕ)
    (u : Jet g (n+1)) :
    u ∈ distinguishedSubmodule g r n ↔ u ∈ distinguishedDomain g r n := by
  change (_ ∧ u.1 ∈ oldScalarSubmodule g n) ↔ _
  rw [mem_oldScalarSubmodule]
  rfl

theorem distinguishedDomain_closed (g : Geometry) (r : ℝ) (n : ℕ) :
    IsClosed (distinguishedDomain g r n) := by
  rw [show distinguishedDomain g r n = formDomain g r (n+1) univ false ∩
      Prod.fst ⁻¹' (oldScalarSubmodule g n : Set (Scalar g (n+1))) by
    ext u
    change (_ ∧ _) ↔ (_ ∧ _)
    exact and_congr_right fun _ => (mem_oldScalarSubmodule g n u.1).symm]
  exact (formDomain_closed g r (n+1) univ false).inter
    ((oldScalarSubmodule_closed g n).preimage continuous_fst)

def distinguishedHilbert (g : Geometry) (r : ℝ) (n : ℕ) :
    Submodule ℂ (HilbertJet g (n+1)) :=
  (distinguishedSubmodule g r n).comap (jetEquiv g (n+1)).toLinearMap

theorem mem_distinguishedHilbert (g : Geometry) (r : ℝ) (n : ℕ)
    (u : HilbertJet g (n+1)) :
    u ∈ distinguishedHilbert g r n ↔
      jetEquiv g (n+1) u ∈ distinguishedDomain g r n :=
  mem_distinguishedSubmodule g r n _

theorem distinguishedHilbert_closed (g : Geometry) (r : ℝ) (n : ℕ) :
    IsClosed (distinguishedHilbert g r n : Set (HilbertJet g (n+1))) := by
  have he : (distinguishedHilbert g r n : Set (HilbertJet g (n+1))) =
      (jetEquiv g (n+1)) ⁻¹' distinguishedDomain g r n := by
    ext u
    exact mem_distinguishedHilbert g r n u
  rw [he]
  exact (distinguishedDomain_closed g r n).preimage (jetEquiv g (n+1)).continuous

theorem bosonic_subset_distinguished (g : Geometry) (hg : geometryValid g)
    (r : ℝ) (n : ℕ) :
    formDomain g r (n+1) univ true ⊆ distinguishedDomain g r n := by
  intro u hu
  refine ⟨bosonicDomain_subset_labelled g r (n+1) univ hu, ?_⟩
  have hf := THW018.scalarCarrier_subset_physicalScalar g hg r (n+1) true
    (subset_closure (show u.1 ∈ Prod.fst '' formDomain g r (n+1) univ true from
      ⟨u, hu, rfl⟩))
  intro π
  filter_upwards [hf.2 rfl (SFLean.Full.Normal.fixFirst π)] with Y hY
  exact (congrArg u.1 (old_reindex_eq n π Y)).symm.trans hY

end SFLean.Full.W.CRM11
