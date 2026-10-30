module

public import SFLean.Full.Contrib.CFD.Dict
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD04
open SFLean.Full.Contrib.CFD SFLean.Full.Thermal.Energy

def coordinates (j : ℕ) : Operators.Ambient j ≃L[ℝ] Config j where
  toLinearEquiv :=
    { toFun := fun X i c => X (i, c)
      invFun := fun X => WithLp.toLp 2 (Function.uncurry X)
      left_inv := fun X => by ext p; cases p; rfl
      right_inv := fun X => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def coordinateEquiv (j : ℕ) : Operators.Ambient j ≃ᵐ Config j :=
  (coordinates j).toHomeomorph.toMeasurableEquiv

theorem uncurry_preserving (j : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin j) (Fin 3) ℝ).symm
      (configLaw (.container univ) j) (Measure.pi fun _ : Direction j => realLaw) := by
  let : Measure.IsAddHaarMeasure realLaw := by unfold realLaw; infer_instance
  refine ⟨(MeasurableEquiv.curry (Fin j) (Fin 3) ℝ).symm.measurable, ?_⟩
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (MeasurableEquiv.curry (Fin j) (Fin 3) ℝ).symm.measurable
    (MeasurableSet.univ_pi hs)]
  have he : (MeasurableEquiv.curry (Fin j) (Fin 3) ℝ).symm ⁻¹' (univ.pi s) =
      univ.pi (fun i => univ.pi (fun c => s (i, c))) := by
    ext X
    simp [Set.mem_pi, MeasurableEquiv.curry, Equiv.curry, Function.uncurry]
  rw [he]
  simp only [configLaw, pointLaw, euclideanLaw, Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : Direction j => realLaw (s p))).symm

theorem coordinates_symm_preserving (j : ℕ) :
    MeasurePreserving (coordinateEquiv j).symm
      (configLaw (.container univ) j) (Operators.ambientLaw j) := by
  let : Measure.IsAddHaarMeasure realLaw := by unfold realLaw; infer_instance
  have hp : MeasurePreserving (WithLp.toLp 2 : (Direction j → ℝ) → Operators.Ambient j)
      (Measure.pi fun _ => realLaw) (Operators.ambientLaw j) := by
    simpa only [realLaw, OrthonormalBasis.addHaar_eq_volume, Operators.ambientLaw,
      volume_pi] using PiLp.volume_preserving_toLp (Direction j)
  exact hp.comp (uncurry_preserving j)

theorem coordinates_preserving (j : ℕ) :
    MeasurePreserving (coordinateEquiv j) (Operators.ambientLaw j)
      (configLaw (.container univ) j) :=
  (coordinates_symm_preserving j).symm

def scalarTransport (U : Set Defs.Paths.R3) (j : ℕ) :
    Scalar (.container (pointEquiv ⁻¹' U)) j ≃ₗᵢ[ℂ] Operators.ContainerL2 j :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ (coordinateEquiv j) (coordinates_preserving j))
    (Lp.compMeasurePreservingₗ ℂ (coordinateEquiv j).symm (coordinates_symm_preserving j))
    (by
      apply LinearMap.ext
      intro f
      change Lp.compMeasurePreserving _ (coordinates_preserving j)
        (Lp.compMeasurePreserving _ (coordinates_symm_preserving j) f) = f
      rw [← Lp.compMeasurePreserving_comp_apply]
      simpa only [MeasurableEquiv.symm_comp_self] using Lp.compMeasurePreserving_id_apply f)
    (by
      apply LinearMap.ext
      intro f
      change Lp ℂ 2 (configLaw (.container univ) j) at f
      change Lp.compMeasurePreserving _ (coordinates_symm_preserving j)
        (Lp.compMeasurePreserving _ (coordinates_preserving j) f) = f
      rw [← Lp.compMeasurePreserving_comp_apply]
      simpa only [MeasurableEquiv.self_comp_symm] using Lp.compMeasurePreserving_id_apply f)

def optionJetEquiv (j : ℕ) :
    (Option (Direction j) → Operators.ContainerL2 j) ≃L[ℂ]
      (Operators.ContainerL2 j × (Direction j → Operators.ContainerL2 j)) where
  toLinearEquiv := LinearEquiv.piOptionEquivProd ℂ
  continuous_toFun := (continuous_apply none).prodMk
    (continuous_pi fun p => continuous_apply (some p))
  continuous_invFun := continuous_pi fun p => by
    cases p with
    | none => exact continuous_fst
    | some p => exact (continuous_apply p).comp continuous_snd

def jetTransport (U : Set Defs.Paths.R3) (j : ℕ) :
    Jet (.container (pointEquiv ⁻¹' U)) j ≃L[ℂ] Operators.ContainerJet j :=
  ((scalarTransport U j).toContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.piCongrRight fun _ : Direction j =>
      (scalarTransport U j).toContinuousLinearEquiv)).trans
    ((optionJetEquiv j).symm.trans (PiLp.continuousLinearEquiv 2 ℂ _).symm)

theorem jetTransport_scalar (U : Set Defs.Paths.R3) (j : ℕ)
    (u : Jet (.container (pointEquiv ⁻¹' U)) j) :
    Operators.scalar (jetTransport U j u) = scalarTransport U j u.1 := rfl

theorem jetTransport_kinetic (U : Set Defs.Paths.R3) (j : ℕ)
    (u : Jet (.container (pointEquiv ⁻¹' U)) j) :
    Operators.kinetic (jetTransport U j u) = kinetic u := by
  change (∑ p : Direction j, ‖scalarTransport U j (u.2 p)‖^2) = _
  simp only [LinearIsometryEquiv.norm_map, kinetic]

theorem scalarTransport_rep (U : Set Defs.Paths.R3) (j : ℕ)
    (u : Scalar (.container (pointEquiv ⁻¹' U)) j) :
    ∀ᵐ X ∂Operators.ambientLaw j, scalarTransport U j u X = u (fun i c => X (i,c)) :=
  Lp.coeFn_compMeasurePreserving u (coordinates_preserving j)

end SFLean.Full.W.CFD04
