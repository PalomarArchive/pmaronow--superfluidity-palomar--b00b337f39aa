module

public import SFLean.W.AMM18.Geometry
public import SFLean.W.SDX004.Actions
public import SFLean.W.F2SAN007.SmoothCore

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.AMM18
open SFLean.Full.Thermal.Sandwich SFLean.Full.Fix2.SAND
open SFLean.Full.W.SDX004

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {N C d : ℕ}

def reindexHomeomorph (π : Equiv.Perm (Fin N)) :
    Configuration X N ≃ₜ Configuration X N where
  toFun := reindex π
  invFun := reindex π.symm
  left_inv x := by funext i; simp [reindex]
  right_inv x := by funext i; simp [reindex]
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

def reindexLinear (π : Equiv.Perm (Fin N)) :
    (Fin N → FlatSpace d) ≃L[ℝ] (Fin N → FlatSpace d) where
  toFun := reindex π
  invFun := reindex π.symm
  left_inv x := by funext i; simp [reindex]
  right_inv x := by funext i; simp [reindex]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

theorem reindexLinear_single (π : Equiv.Perm (Fin N)) (i : Fin N) (v : FlatSpace d) :
    reindexLinear π (Pi.single i v) = Pi.single (π.symm i) v := by
  classical
  funext j
  change (Pi.single i v : Fin N → FlatSpace d) (π j) =
    (Pi.single (π.symm i) v : Fin N → FlatSpace d) j
  by_cases hj : j = π.symm i
  · subst j
    simp
  · have hji : π j ≠ i := fun h => hj ((Equiv.eq_symm_apply π).mpr h)
    simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hji]

omit [MeasurableSpace X] [MetricSpace X] in
theorem liftedDerivative_reindex (R : FlatCharts X d) {f : Configuration X N → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : Fin N → FlatSpace d => f (fun i => R.project (y i))))
    (π : Equiv.Perm (Fin N)) (p : Fin N × Fin d) :
    liftedDerivative R (f ∘ reindex π) p =
      (liftedDerivative R f (π.symm p.1, p.2)) ∘ reindex π := by
  funext x
  change (fderiv ℝ ((fun y : Fin N → FlatSpace d => f (fun i => R.project (y i))) ∘
      reindexLinear π) (fun i => R.representative (x i)))
        (Pi.single p.1 (EuclideanSpace.basisFun (Fin d) ℝ p.2)) = _
  rw [fderiv_comp _ (hf.differentiable (by simp)).differentiableAt
    (reindexLinear π).differentiableAt, (reindexLinear π).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    reindexLinear_single]
  rfl

variable (B : ColorGeometry X N C) (hB : ColorBounds B)
  (hperm : PermutationInvariantLaw B)

def sectorPull (π : Equiv.Perm (Fin N)) (σ : Assignment N C) :
    SectorSpace B (reindex π σ) →ₗᵢ[ℂ] SectorSpace B σ :=
  Lp.compMeasurePreservingₗᵢ ℂ (reindex π) (colorRestricted_preserving B hB hperm π σ)

def jetIndex (π : Equiv.Perm (Fin N)) (p : Option (Fin N × Fin d)) :
    Option (Fin N × Fin d) := p.map fun q => (π.symm q.1, q.2)

def sectorJetPull (π : Equiv.Perm (Fin N)) (σ : Assignment N C) :
    SectorJet (d := d) B (reindex π σ) →L[ℂ] SectorJet (d := d) B σ where
  toFun z := WithLp.toLp 2 (fun p => sectorPull B hB hperm π σ (z (jetIndex π p)))
  map_add' z w := by ext p; simp [map_add]
  map_smul' c z := by ext p; simp [map_smul]
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
    (sectorPull B hB hperm π σ).continuous.comp (PiLp.continuous_apply 2 _ (jetIndex π p)))

theorem sectorJetPull_core (R : FlatCharts X d) (π : Equiv.Perm (Fin N))
    (σ : Assignment N C) {z : SectorJet (d := d) B (reindex π σ)}
    (hz : z ∈ sectorSmoothCore B R (reindex π σ)) :
    sectorJetPull B hB hperm π σ z ∈ sectorSmoothCore B R σ := by
  rcases hz with ⟨f, hfs, hfc, hS, hf, hdf, rfl⟩
  let hp := colorRestricted_preserving B hB hperm π σ
  have hfs' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : Fin N → FlatSpace d => (f ∘ reindex π) (fun i => R.project (y i))) :=
    hfs.comp (reindexLinear π).contDiff
  have hf' : MemLp (f ∘ reindex π) 2 (B.law.restrict (colorAllowed B σ)) :=
    hf.comp_measurePreserving hp
  have hd' (p : Fin N × Fin d) :
      MemLp (liftedDerivative R (f ∘ reindex π) p) 2 (B.law.restrict (colorAllowed B σ)) := by
    rw [liftedDerivative_reindex R hfs π p]
    exact (hdf (π.symm p.1, p.2)).comp_measurePreserving hp
  refine ⟨f ∘ reindex π, hfs', hfc.comp_homeomorph (reindexHomeomorph π), ?_, hf', hd', ?_⟩
  · intro x hx
    apply (colorAllowed_reindex B π σ x).mp
    exact hS (tsupport_comp_subset_preimage f (reindexHomeomorph π).continuous hx)
  · apply PiLp.ext
    intro p
    cases p with
    | none => exact Lp.toLp_compMeasurePreserving hf hp
    | some p =>
      change sectorPull B hB hperm π σ ((hdf (π.symm p.1, p.2)).toLp _) = (hd' p).toLp _
      change Lp.compMeasurePreserving (reindex π) hp
        ((hdf (π.symm p.1, p.2)).toLp _) = (hd' p).toLp _
      rw [Lp.toLp_compMeasurePreserving]
      exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x =>
        (congrFun (liftedDerivative_reindex R hfs π p) x).symm)

theorem sectorJetPull_closure (R : FlatCharts X d) (π : Equiv.Perm (Fin N))
    (σ : Assignment N C) {z : SectorJet (d := d) B (reindex π σ)}
    (hz : z ∈ closure (sectorSmoothCore B R (reindex π σ))) :
    sectorJetPull B hB hperm π σ z ∈ closure (sectorSmoothCore B R σ) :=
  map_mem_closure (sectorJetPull B hB hperm π σ).continuous hz
    (fun _ h => sectorJetPull_core B hB hperm R π σ h)

end SFLean.Full.W.AMM18
