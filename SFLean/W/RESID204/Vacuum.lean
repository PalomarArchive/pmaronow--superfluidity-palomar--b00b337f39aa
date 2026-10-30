module

public import SFLean.W.RESID204.Product

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID204
open Thermal.Energy Contrib.ACAL21

def vacuumEquiv (g : Geometry) : ℂ ≃ₗᵢ[ℂ] Scalar g 0 := by
  let : IsProbabilityMeasure (configLaw g 0) := by
    let := THW079.pointLaw_sigmaFinite g
    exact ⟨by simp [configLaw]⟩
  let l : ℂ →ₗᵢ[ℂ] Scalar g 0 :=
    { Lp.constₗ 2 (configLaw g 0) ℂ with
      norm_map' := fun c => by
        change ‖Lp.const 2 (configLaw g 0) c‖ = ‖c‖
        rw [Lp.norm_const' (p := 2) (μ := configLaw g 0) (c := c) (by norm_num) (by norm_num)]
        simp [Measure.real] }
  apply LinearIsometryEquiv.ofSurjective l
  intro f
  refine ⟨f default, ?_⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_const (p := 2) (μ := configLaw g 0) (c := f default)] with x hx
  exact hx.trans (congrArg f (Subsingleton.elim default x))

def vacuumBasis (g : Geometry) : HilbertBasis (MiddleIndex 0) ℂ (Scalar g 0) :=
  mapBasis (OrthonormalBasis.singleton (MiddleIndex 0) ℂ).toHilbertBasis (vacuumEquiv g)

theorem middleBasis_exists (g : Geometry) (one : HilbertBasis ℕ ℂ (Scalar g 1))
    (n : ℕ) : Nonempty (HilbertBasis (MiddleIndex n) ℂ (Scalar g n)) := by
  induction n with
  | zero => exact ⟨vacuumBasis g⟩
  | succ n ih =>
    obtain ⟨b⟩ := ih
    exact ⟨reindexBasis (configProductBasis b one)
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (n+1) => ℕ)))⟩

end SFLean.Full.W.RESID204
