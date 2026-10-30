module

public import SFLean.W.UFK07S.Tiling
public import SFLean.W.HFKA06.KernelMeasurability
public import SFLean.W.RESID413S.Semigroup

@[expose] public section

/-! One-particle torus coordinates: the native configuration law on the cell
and the flat periodic law on `Direction 1 → AddCircle L`. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FRONT202O
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.BHYP

/-- Curried coordinates of one particle. -/
def curryEquiv : (Direction 1 → ℝ) ≃ᵐ Config 1 := MeasurableEquiv.curry (Fin 1) (Fin 3) ℝ

theorem curryEquiv_apply (x : Direction 1 → ℝ) (i : Fin 1) (c : Fin 3) :
    curryEquiv x i c = x (i, c) := rfl

theorem curryEquiv_symm_apply (X : Config 1) (p : Direction 1) :
    curryEquiv.symm X p = X p.1 p.2 := rfl

theorem uncurry_preserving_torus (L : OAI.HardSphere.Length) :
    MeasurePreserving curryEquiv.symm (configLaw (.torus L) 1)
      (UFK07S.cellLaw (Direction 1) L) := by
  let : SigmaFinite (realLaw.restrict (Ico 0 L.val)) := by unfold realLaw; infer_instance
  let : SigmaFinite (Operators.realLebesgue.restrict (Ico 0 L.val)) := by
    unfold Operators.realLebesgue; infer_instance
  refine ⟨curryEquiv.symm.measurable, ?_⟩
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply curryEquiv.symm.measurable (MeasurableSet.univ_pi hs)]
  have he : curryEquiv.symm ⁻¹' (univ.pi s) =
      univ.pi (fun i => univ.pi (fun c => s (i, c))) := by
    ext X
    simp [Set.mem_pi, curryEquiv, MeasurableEquiv.curry, Equiv.curry, Function.uncurry]
  rw [he]
  simp only [configLaw, pointLaw, Measure.pi_pi]
  rw [Fintype.prod_prod_type]
  rfl

theorem curry_preserving_torus (L : OAI.HardSphere.Length) :
    MeasurePreserving curryEquiv (UFK07S.cellLaw (Direction 1) L)
      (configLaw (.torus L) 1) :=
  (uncurry_preserving_torus L).symm

/-- Projection of a configuration to the flat torus. -/
def projOne (L : OAI.HardSphere.Length) (X : Config 1) : Periodic (Direction 1) L :=
  periodicProject (Direction 1) L (curryEquiv.symm X)

/-- Representative of a flat torus point in the fundamental cell. -/
def repOne (L : OAI.HardSphere.Length) (θ : Periodic (Direction 1) L) : Config 1 :=
  curryEquiv (periodicRepresentative (Direction 1) L θ)

theorem continuous_projOne (L : OAI.HardSphere.Length) : Continuous (projOne L) := by
  unfold projOne periodicProject
  exact continuous_pi fun p => (AddCircle.continuous_mk' L.val).comp
    ((continuous_apply p.2).comp (continuous_apply p.1))

theorem measurable_repOne (L : OAI.HardSphere.Length) : Measurable (repOne L) :=
  curryEquiv.measurable.comp (HFKA06.measurable_periodicRepresentative (Direction 1) L)

theorem projOne_repOne (L : OAI.HardSphere.Length) (θ : Periodic (Direction 1) L) :
    projOne L (repOne L θ) = θ :=
  UFK07S.project_representative θ

theorem configLaw_torus_cell (L : OAI.HardSphere.Length) :
    ∀ᵐ X ∂configLaw (.torus L) 1, curryEquiv.symm X ∈ UFK07S.cell (Direction 1) L :=
  (uncurry_preserving_torus L).quasiMeasurePreserving.ae (UFK07S.cellLaw_ae_mem _ L)

theorem repOne_projOne_of_cell (L : OAI.HardSphere.Length) {X : Config 1}
    (hX : curryEquiv.symm X ∈ UFK07S.cell (Direction 1) L) :
    repOne L (projOne L X) = X := by
  unfold repOne projOne
  rw [UFK07S.representative_project _ L hX]
  exact curryEquiv.apply_symm_apply X

theorem repOne_projOne (L : OAI.HardSphere.Length) :
    ∀ᵐ X ∂configLaw (.torus L) 1, repOne L (projOne L X) = X := by
  filter_upwards [configLaw_torus_cell L] with X hX
  exact repOne_projOne_of_cell L hX

theorem projOne_preserving (L : OAI.HardSphere.Length) :
    MeasurePreserving (projOne L) (configLaw (.torus L) 1) (periodicLaw (Direction 1) L) := by
  refine ⟨(continuous_projOne L).measurable, ?_⟩
  have hp : Measurable (periodicProject (Direction 1) L) := by
    have hc : Continuous (periodicProject (Direction 1) L) := by
      unfold periodicProject; fun_prop
    exact hc.measurable
  change (configLaw (.torus L) 1).map (periodicProject (Direction 1) L ∘ curryEquiv.symm) = _
  rw [← Measure.map_map hp curryEquiv.symm.measurable, (uncurry_preserving_torus L).map_eq,
    UFK07S.cellLaw_project]

theorem repOne_preserving (L : OAI.HardSphere.Length) :
    MeasurePreserving (repOne L) (periodicLaw (Direction 1) L) (configLaw (.torus L) 1) := by
  refine ⟨measurable_repOne L, ?_⟩
  rw [← (projOne_preserving L).map_eq, Measure.map_map (measurable_repOne L)
    (continuous_projOne L).measurable]
  have h : (repOne L ∘ projOne L) =ᵐ[configLaw (.torus L) 1] id := repOne_projOne L
  rw [Measure.map_congr h, Measure.map_id]

/-- The L² isometry between the native torus scalars and the flat periodic scalars. -/
def torusScalarEquiv (L : OAI.HardSphere.Length) :
    Scalar (.torus L) 1 ≃ₗᵢ[ℂ] PeriodicL2 (Direction 1) L :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ (repOne L) (repOne_preserving L))
    (Lp.compMeasurePreservingₗ ℂ (projOne L) (projOne_preserving L))
    (by
      apply LinearMap.ext
      intro F
      change Lp.compMeasurePreserving (repOne L) (repOne_preserving L)
        (Lp.compMeasurePreserving (projOne L) (projOne_preserving L) F) = F
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (projOne L) (projOne_preserving L) F) (repOne_preserving L),
        (repOne_preserving L).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving F (projOne_preserving L))] with θ h1 h2
      rw [h1]
      simp only [Function.comp_apply] at h2 ⊢
      rw [h2, projOne_repOne])
    (by
      apply LinearMap.ext
      intro g
      change Lp.compMeasurePreserving (projOne L) (projOne_preserving L)
        (Lp.compMeasurePreserving (repOne L) (repOne_preserving L) g) = g
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (repOne L) (repOne_preserving L) g) (projOne_preserving L),
        (projOne_preserving L).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving g (repOne_preserving L)),
        repOne_projOne L] with X h1 h2 h3
      rw [h1]
      simp only [Function.comp_apply] at h2 ⊢
      rw [h2, h3])

theorem torusScalarEquiv_toLp (L : OAI.HardSphere.Length) {f : Config 1 → ℂ}
    (hf : MemLp f 2 (configLaw (.torus L) 1)) :
    torusScalarEquiv L (hf.toLp f) =
      (hf.comp_measurePreserving (repOne_preserving L)).toLp (f ∘ repOne L) := rfl

theorem torusScalarEquiv_symm_toLp (L : OAI.HardSphere.Length) {F : Periodic (Direction 1) L → ℂ}
    (hF : MemLp F 2 (periodicLaw (Direction 1) L)) :
    (torusScalarEquiv L).symm (hF.toLp F) =
      (hF.comp_measurePreserving (projOne_preserving L)).toLp (F ∘ projOne L) := rfl

theorem torusScalarEquiv_ae (L : OAI.HardSphere.Length) (g : Scalar (.torus L) 1) :
    ∀ᵐ θ ∂periodicLaw (Direction 1) L, torusScalarEquiv L g θ = g (repOne L θ) :=
  Lp.coeFn_compMeasurePreserving g (repOne_preserving L)

theorem torusScalarEquiv_symm_ae (L : OAI.HardSphere.Length)
    (F : PeriodicL2 (Direction 1) L) :
    ∀ᵐ X ∂configLaw (.torus L) 1, (torusScalarEquiv L).symm F X = F (projOne L X) :=
  Lp.coeFn_compMeasurePreserving F (projOne_preserving L)

end SFLean.Full.W.FRONT202O
