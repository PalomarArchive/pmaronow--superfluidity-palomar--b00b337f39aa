module

public import SFLean.W.CRM10.Coordinates

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.CRM10
open SFLean.Full.Thermal.Energy

def jetEquiv (U : Set Point) (j : ℕ) :
    Jet (.container U) j ≃L[ℂ] Operators.ContainerJet j where
  toFun u := Operators.makeJet (scalarEquiv U j u.1)
    (fun p => scalarEquiv U j (u.2 p))
  invFun u := ((scalarEquiv U j).symm (Operators.scalar u),
    fun p => (scalarEquiv U j).symm (Operators.gradient u p))
  left_inv u := by
    apply Prod.ext
    · exact (scalarEquiv U j).symm_apply_apply _
    · funext p
      exact (scalarEquiv U j).symm_apply_apply _
  right_inv u := by
    apply PiLp.ext
    intro p
    cases p <;> exact (scalarEquiv U j).apply_symm_apply _
  map_add' u v := by
    apply PiLp.ext
    intro p
    cases p <;> exact map_add (scalarEquiv U j) _ _
  map_smul' c u := by
    apply PiLp.ext
    intro p
    cases p <;> exact map_smul (scalarEquiv U j) _ _
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro p
    cases p with
    | none => exact (scalarEquiv U j).continuous.comp continuous_fst
    | some p =>
      exact (scalarEquiv U j).continuous.comp ((continuous_apply p).comp continuous_snd)
  continuous_invFun :=
    ((scalarEquiv U j).symm.continuous.comp (PiLp.continuous_apply 2 _ none)).prodMk
      (continuous_pi fun p => (scalarEquiv U j).symm.continuous.comp
        (PiLp.continuous_apply 2 _ (some p)))

theorem jetEquiv_scalar (U : Set Point) (j : ℕ) (u : Jet (.container U) j) :
    Operators.scalar (jetEquiv U j u) = scalarEquiv U j u.1 := rfl

theorem jetEquiv_scalar_norm (U : Set Point) (j : ℕ) (u : Jet (.container U) j) :
    ‖Operators.scalar (jetEquiv U j u)‖ = ‖u.1‖ := (scalarEquiv U j).norm_map _

theorem jetEquiv_kinetic (U : Set Point) (j : ℕ) (u : Jet (.container U) j) :
    Operators.kinetic (jetEquiv U j u) = kinetic u := by
  change (∑ p, ‖scalarEquiv U j (u.2 p)‖ ^ 2) = _
  simp only [LinearIsometryEquiv.norm_map, kinetic]

theorem unflat_basis (j : ℕ) (p : Direction j) :
    (flatEquiv j).symm (EuclideanSpace.basisFun (Direction j) ℝ p) =
      Pi.single p.1 (Pi.single p.2 1) := by
  funext i c
  by_cases hi : i = p.1 <;> by_cases hc : c = p.2 <;>
    simp [flatEquiv, uncurryLinear, EuclideanSpace.basisFun_apply,
      Prod.ext_iff, hi, hc]

theorem flat_basis (j : ℕ) (p : Direction j) :
    flatEquiv j (Pi.single p.1 (Pi.single p.2 1)) =
      EuclideanSpace.basisFun (Direction j) ℝ p := by
  rw [← unflat_basis, (flatEquiv j).apply_symm_apply]

theorem derivative_unflat {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ ∞ f) (p : Direction j) :
    Operators.ambientDerivative j (f ∘ (flatEquiv j).symm) p =
      derivative j f p ∘ (flatEquiv j).symm := by
  funext X
  unfold Operators.ambientDerivative derivative
  rw [fderiv_comp _ (hf.differentiable (by simp)).differentiableAt
    (flatEquiv j).symm.differentiableAt, (flatEquiv j).symm.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, unflat_basis]
  rfl

theorem derivative_flat {j : ℕ} {f : Operators.Ambient j → ℂ}
    (hf : ContDiff ℝ ∞ f) (p : Direction j) :
    derivative j (f ∘ flatEquiv j) p =
      Operators.ambientDerivative j f p ∘ flatEquiv j := by
  funext X
  unfold Operators.ambientDerivative derivative
  rw [fderiv_comp _ (hf.differentiable (by simp)).differentiableAt
    (flatEquiv j).differentiableAt, (flatEquiv j).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, flat_basis]
  rfl

theorem flat_permute (j : ℕ) (π : Equiv.Perm (Fin j)) (X : Config j) :
    flatEquiv j (fun i => X (π i)) = Operators.ambientPermute π (flatEquiv j X) := rfl

theorem unflat_permute (j : ℕ) (π : Equiv.Perm (Fin j)) (X : Operators.Ambient j) :
    (flatEquiv j).symm (Operators.ambientPermute π X) =
      fun i => (flatEquiv j).symm X (π i) := rfl

end SFLean.Full.W.CRM10
