module

public import SFLean.Full.Contrib.RESID219.CoreCoordinates

@[expose] public section

noncomputable section
open Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID219
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID219

theorem continuous_kinetic (g : Geometry) (j : ℕ) :
    Continuous (kinetic : Jet g j → ℝ) := by
  unfold kinetic
  exact continuous_finsetSum _ fun p _ =>
    (((continuous_apply p).comp continuous_snd).norm.pow 2)

theorem product_coordinates_extend {U : Set Point} {j : ℕ}
    (a : ℕ → ℝ)
    (C : Scalar (.container U) j →L[ℂ] lp (fun _ : ProductIndex j => ℂ) 2)
    (hcore : ∀ u ∈ smoothCore (.container U) (-1) j univ false,
      ‖C u.1‖ = ‖u.1‖ ∧ ∀ S : Finset (ProductIndex j),
        ∑ m ∈ S, productEnergy a m * ‖C u.1 m‖ ^ 2 ≤ kinetic u) :
    ∀ u ∈ formDomain (.container U) (-1) j univ false,
      ‖C u.1‖ = ‖u.1‖ ∧ ∀ S : Finset (ProductIndex j),
        ∑ m ∈ S, productEnergy a m * ‖C u.1 m‖ ^ 2 ≤ kinetic u := by
  intro u hu
  have hnorm : IsClosed {v : Jet (.container U) j | ‖C v.1‖ = ‖v.1‖} :=
    isClosed_eq (C.continuous.comp continuous_fst).norm continuous_fst.norm
  refine ⟨closure_minimal (fun v hv => (hcore v hv).1) hnorm hu, ?_⟩
  intro S
  apply closure_minimal (fun v hv => (hcore v hv).2 S) ?_ hu
  apply isClosed_le ?_ (continuous_kinetic (.container U) j)
  apply continuous_finsetSum
  intro m _
  exact continuous_const.mul
    ((((lp.evalCLM ℂ (fun _ : ProductIndex j => ℂ) 2 m).continuous.comp
      (C.continuous.comp continuous_fst)).norm).pow 2)

theorem ProductCoordinateExpansionStatement_of_core
    (h : CoreProductCoordinatesStatement) : ProductCoordinateExpansionStatement := by
  intro U hU a ha j hj
  obtain ⟨C, hC⟩ := h U hU a ha j hj
  let c : Scalar (.container U) j →ₗ[ℂ] (ProductIndex j → ℂ) :=
    LinearMap.pi fun m => (lp.evalₗ (fun _ : ProductIndex j => ℂ) 2 m).comp C.toLinearMap
  refine ⟨c, ?_⟩
  intro u hu
  obtain ⟨hnorm, henergy⟩ := product_coordinates_extend a C hC u hu
  refine ⟨?_, henergy⟩
  change HasSum (fun m => ‖C u.1 m‖ ^ 2) (‖u.1‖ ^ 2)
  have hs := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (C u.1)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hnorm] using hs

end SFLean.Full.W.RESID219
