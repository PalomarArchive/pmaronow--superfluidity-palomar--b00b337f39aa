module

public import SFLean.Full.Thermal.Energy.Foundations
public import OAI.Analysis.HardSphere.Geometry.ConfigurationPath

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW018
open SFLean.Full.Thermal.Energy

theorem scalarCarrier_eq_smooth_closure (g : Geometry) (r : ℝ) (j : ℕ) (b : Bool) :
    scalarCarrier g r j b = closure (Prod.fst '' smoothCore g r j univ b) := by
  apply Subset.antisymm
  · apply closure_minimal
    · rintro f ⟨u, hu, rfl⟩
      exact map_mem_closure continuous_fst hu (fun u hu => ⟨u, hu, rfl⟩)
    · exact isClosed_closure
  · exact closure_mono (image_mono subset_closure)

theorem allowed_isOpen (g : Geometry) (hg : geometryValid g) (r : ℝ) (j : ℕ) :
    IsOpen (allowed g r j univ) := by
  have hregion : IsOpen (physicalRegion g) := by
    cases g with
    | torus L => exact isOpen_univ
    | container U => exact hg.1.1
  have hdist (i k : Fin j) : Continuous (fun X : Config j => distance g (X i) (X k)) := by
    cases g with
    | torus L => unfold distance OAI.HardSphere.torusDistance; fun_prop
    | container U => unfold distance; fun_prop
  have heq : allowed g r j univ =
      (⋂ i : Fin j, {X : Config j | X i ∈ physicalRegion g}) ∩
      ⋂ i : Fin j, ⋂ k : Fin j, ⋂ (_ : i ≠ k),
        {X : Config j | r < distance g (X i) (X k)} := by
    ext X
    simp [allowed]
  rw [heq]
  exact (isOpen_iInter_of_finite fun i => hregion.preimage (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (hdist i k))

theorem pointLaw_sigmaFinite (g : Geometry) : SigmaFinite (pointLaw g) := by
  cases g with
  | torus L => dsimp [pointLaw, realLaw]; infer_instance
  | container U => dsimp [pointLaw, euclideanLaw, realLaw]; infer_instance

theorem reindex_measurePreserving (g : Geometry) (j : ℕ) (π : Equiv.Perm (Fin j)) :
    MeasurePreserving (fun X : Config j => fun i => X (π i))
      (configLaw g j) (configLaw g j) := by
  letI := pointLaw_sigmaFinite g
  have h := measurePreserving_piCongrLeft (fun _ : Fin j => pointLaw g) π.symm
  convert h using 1
  · funext X i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  · rfl
  · rfl

def reindexScalar (g : Geometry) (j : ℕ) (π : Equiv.Perm (Fin j)) :
    Scalar g j →ₗᵢ[ℂ] Scalar g j :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (reindex_measurePreserving g j π)

theorem reindexScalar_ae (g : Geometry) (j : ℕ) (π : Equiv.Perm (Fin j))
    (f : Scalar g j) : reindexScalar g j π f =ᵐ[configLaw g j]
      (fun X => f (fun i => X (π i))) :=
  Lp.coeFn_compMeasurePreserving f (reindex_measurePreserving g j π)

theorem symmetric_iff_reindexScalar (g : Geometry) (j : ℕ) (f : Scalar g j) :
    (∀ π : Equiv.Perm (Fin j), (fun X => f (fun i => X (π i))) =ᵐ[configLaw g j] f) ↔
    ∀ π : Equiv.Perm (Fin j), reindexScalar g j π f = f := by
  constructor
  · intro h π
    exact Lp.ext ((reindexScalar_ae g j π f).trans (h π))
  · intro h π
    have hh := reindexScalar_ae g j π f
    rw [h π] at hh
    exact hh.symm

theorem scalar_support_isClosed (g : Geometry) (r : ℝ) (j : ℕ)
    (hA : MeasurableSet (allowed g r j univ)) :
    IsClosed {f : Scalar g j | ∀ᵐ X ∂configLaw g j,
      X ∉ allowed g r j univ → f X = 0} := by
  let m : Config j → ℂ := (allowed g r j univ)ᶜ.indicator (fun _ => 1)
  have hm : MemLp m ∞ (configLaw g j) := (memLp_top_const (1 : ℂ)).indicator hA.compl
  have heq : {f : Scalar g j | ∀ᵐ X ∂configLaw g j,
      X ∉ allowed g r j univ → f X = 0} =
      {f | OAI.L2Multiplier.clm m hm f = 0} := by
    ext f
    constructor
    · intro hf
      apply Lp.ext
      filter_upwards [OAI.L2Multiplier.coe_clm m hm f, hf,
        Lp.coeFn_zero ℂ 2 (configLaw g j)] with X hX hzero hz
      rw [hz]
      by_cases hmem : X ∈ allowed g r j univ
      · simpa [m, hmem] using hX
      · simpa [m, hmem, hzero hmem] using hX
    · intro hf
      filter_upwards [OAI.L2Multiplier.coe_clm m hm f,
        Lp.coeFn_zero ℂ 2 (configLaw g j)] with X hX hz
      intro hmem
      rw [hf, hz] at hX
      simpa [m, hmem] using hX.symm
  rw [heq]
  exact isClosed_eq (OAI.L2Multiplier.clm m hm).continuous continuous_const

theorem physicalScalar_isClosed (g : Geometry) (hg : geometryValid g)
    (r : ℝ) (j : ℕ) (b : Bool) : IsClosed (physicalScalar g r j b) := by
  have heq : physicalScalar g r j b =
      {f : Scalar g j | ∀ᵐ X ∂configLaw g j, X ∉ allowed g r j univ → f X = 0} ∩
      ⋂ (_ : b = true), ⋂ π : Equiv.Perm (Fin j),
        {f | reindexScalar g j π f = f} := by
    ext f
    simp only [physicalScalar, mem_setOf_eq, mem_inter_iff, mem_iInter]
    exact and_congr_right (fun _ => forall_congr' fun _ => symmetric_iff_reindexScalar g j f)
  rw [heq]
  exact (scalar_support_isClosed g r j (allowed_isOpen g hg r j).measurableSet).inter
    (isClosed_iInter fun _ => isClosed_iInter fun π =>
      isClosed_eq (reindexScalar g j π).continuous continuous_id)

theorem smoothCore_scalar_mem_physical (g : Geometry) (r : ℝ) (j : ℕ) (b : Bool)
    {u : Jet g j} (hu : u ∈ smoothCore g r j univ b) :
    u.1 ∈ physicalScalar g r j b := by
  rcases hu with ⟨f, hf, hp, hc, hs, hb, hLp, hd, rfl⟩
  constructor
  · filter_upwards [hLp.coeFn_toLp] with X hX
    intro hmem
    rw [hX]
    exact image_eq_zero_of_notMem_tsupport (fun h => hmem (hs h))
  · intro hboson π
    have hcomp := (reindex_measurePreserving g j π).quasiMeasurePreserving.ae_eq hLp.coeFn_toLp
    filter_upwards [hcomp, hLp.coeFn_toLp] with X hX hY
    exact hX.trans ((hb hboson π X).trans hY.symm)

theorem scalarCarrier_subset_physicalScalar (g : Geometry) (hg : geometryValid g)
    (r : ℝ) (j : ℕ) (b : Bool) : scalarCarrier g r j b ⊆ physicalScalar g r j b := by
  rw [scalarCarrier_eq_smooth_closure]
  apply closure_minimal _ (physicalScalar_isClosed g hg r j b)
  rintro f ⟨u, hu, rfl⟩
  exact smoothCore_scalar_mem_physical g r j b hu

end SFLean.Full.W.THW018
