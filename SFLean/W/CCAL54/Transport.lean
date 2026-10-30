module

public import SFLean.W.CCAL54.Coordinates

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CCAL54
open SFLean.Full.Thermal.Energy

theorem scalar_roundtrip_native (j : ℕ) (u : Scalar (.container univ) j) :
    Lp.compMeasurePreserving (ambientEquiv j) (ambient_preserving j)
      (Lp.compMeasurePreserving (ambientEquiv j).symm (ambient_symm_preserving j) u) = u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving _ (ambient_symm_preserving j) u) (ambient_preserving j),
    (ambient_preserving j).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving u (ambient_symm_preserving j))] with X h₁ h₂
  exact h₁.trans (h₂.trans (congrArg u ((ambientEquiv j).symm_apply_apply X)))

theorem scalar_roundtrip_ambient (j : ℕ) (u : SFLean.Full.Operators.ContainerL2 j) :
    Lp.compMeasurePreserving (ambientEquiv j).symm (ambient_symm_preserving j)
      (Lp.compMeasurePreserving (ambientEquiv j) (ambient_preserving j) u) = u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving _ (ambient_preserving j) u) (ambient_symm_preserving j),
    (ambient_symm_preserving j).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving u (ambient_preserving j))] with X h₁ h₂
  exact h₁.trans (h₂.trans (congrArg u ((ambientEquiv j).apply_symm_apply X)))

def scalarTransport (j : ℕ) :
    Scalar (.container univ) j ≃ₗᵢ[ℂ] SFLean.Full.Operators.ContainerL2 j :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ (ambientEquiv j).symm (ambient_symm_preserving j))
    (Lp.compMeasurePreservingₗ ℂ (ambientEquiv j) (ambient_preserving j))
    (LinearMap.ext (scalar_roundtrip_ambient j))
    (LinearMap.ext (scalar_roundtrip_native j))

def jetTransport (j : ℕ) :
    Jet (.container univ) j ≃L[ℂ] SFLean.Full.Operators.ContainerJet j where
  toFun u := SFLean.Full.Operators.makeJet (scalarTransport j u.1)
    (fun p => scalarTransport j (u.2 p))
  invFun u := ((scalarTransport j).symm (SFLean.Full.Operators.scalar u),
    fun p => (scalarTransport j).symm (SFLean.Full.Operators.gradient u p))
  left_inv u := by
    apply Prod.ext
    · exact (scalarTransport j).symm_apply_apply _
    · funext p
      exact (scalarTransport j).symm_apply_apply _
  right_inv u := by
    apply PiLp.ext
    intro p
    cases p <;> exact (scalarTransport j).apply_symm_apply _
  map_add' u v := by
    apply PiLp.ext
    intro p
    cases p <;> exact map_add (scalarTransport j) _ _
  map_smul' c u := by
    apply PiLp.ext
    intro p
    cases p <;> exact map_smul (scalarTransport j) c _
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p : Option (Direction j) => by
    cases p with
    | none => exact (scalarTransport j).continuous.comp continuous_fst
    | some p => exact (scalarTransport j).continuous.comp ((continuous_apply p).comp continuous_snd))
  continuous_invFun :=
    ((scalarTransport j).symm.continuous.comp (PiLp.continuous_apply 2 _ none)).prodMk
      (continuous_pi fun p => (scalarTransport j).symm.continuous.comp
        (PiLp.continuous_apply 2 _ (some p)))

theorem jetTransport_scalar (j : ℕ) (u : Jet (.container univ) j) :
    SFLean.Full.Operators.scalar (jetTransport j u) = scalarTransport j u.1 := rfl

theorem jetTransport_gradient (j : ℕ) (u : Jet (.container univ) j) (p : Direction j) :
    SFLean.Full.Operators.gradient (jetTransport j u) p = scalarTransport j (u.2 p) := rfl

theorem jetTransport_kinetic (j : ℕ) (u : Jet (.container univ) j) :
    SFLean.Full.Operators.kinetic (jetTransport j u) = kinetic u := by
  change (∑ p : Direction j, ‖scalarTransport j (u.2 p)‖ ^ 2) = _
  simp only [LinearIsometryEquiv.norm_map, kinetic]

theorem scalarTransport_toLp (j : ℕ) {f : Config j → ℂ}
    (hf : MemLp f 2 (configLaw (.container univ) j))
    (hg : MemLp (f ∘ (ambientEquiv j).symm) 2 (SFLean.Full.Operators.ambientLaw j)) :
    scalarTransport j (hf.toLp f) = hg.toLp (f ∘ (ambientEquiv j).symm) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (hf.toLp f) (ambient_symm_preserving j),
    (ambient_symm_preserving j).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp,
    hg.coeFn_toLp] with X h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

theorem scalarTransport_toLp_eq (j : ℕ) {f : Config j → ℂ}
    {g : SFLean.Full.Operators.Ambient j → ℂ}
    (hf : MemLp f 2 (configLaw (.container univ) j))
    (hg : MemLp g 2 (SFLean.Full.Operators.ambientLaw j))
    (he : ∀ Y, f ((ambientEquiv j).symm Y) = g Y) :
    scalarTransport j (hf.toLp f) = hg.toLp g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (hf.toLp f) (ambient_symm_preserving j),
    (ambient_symm_preserving j).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp,
    hg.coeFn_toLp] with X h₁ h₂ h₃
  exact h₁.trans (h₂.trans ((he X).trans h₃.symm))

end SFLean.Full.W.CCAL54
