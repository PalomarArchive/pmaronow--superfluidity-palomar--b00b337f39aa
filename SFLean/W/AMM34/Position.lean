module

public import SFLean.Full.Contrib.AMM34.Kernel
public import SFLean.W.AMM34.Product

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM34
open SFLean.Full.Defs.Paths (R3 Start)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib
open SFLean.Full.Contrib.AMM34

theorem singlePosition_sigmaFinite (g : Geometry) : SigmaFinite (singlePosition g) := by
  have : SigmaFinite SFLean.Full.Defs.Paths.euclideanLebesgue := by
    dsimp [SFLean.Full.Defs.Paths.euclideanLebesgue]
    infer_instance
  cases g <;> dsimp [singlePosition] <;> infer_instance

theorem positionLaw_pi (g : Geometry) (J : ℕ) :
    positionLaw g J = Measure.pi (fun _ : Fin J => singlePosition g) := by
  have : SigmaFinite SFLean.Full.Defs.Paths.euclideanLebesgue := by
    dsimp [SFLean.Full.Defs.Paths.euclideanLebesgue]
    infer_instance
  cases g with
  | container U => rfl
  | torus L =>
    change (Measure.pi (fun _ : Fin J => SFLean.Full.Defs.Paths.euclideanLebesgue)).restrict
      (SFLean.Full.Defs.Paths.fundamentalCube J L) = _
    have hs : SFLean.Full.Defs.Paths.fundamentalCube J L =
        univ.pi (fun _ : Fin J => {x : R3 | ∀ c : Fin 3, x c ∈ Ico 0 L.val}) := by
      ext X
      simp [SFLean.Full.Defs.Paths.fundamentalCube, Set.mem_pi]
    rw [hs, Measure.restrict_pi_pi]
    rfl

theorem lintegral_position_one (g : Geometry) (f : R3 → ℝ≥0∞) :
    (∫⁻ X, f (X 0) ∂positionLaw g 1) = ∫⁻ x, f x ∂singlePosition g := by
  rw [positionLaw_pi]
  convert!
    (measurePreserving_funUnique (singlePosition g) (Fin 1)).lintegral_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) R3).measurableEmbedding
      f using 1

theorem auxiliaryTrace_diagonal (q : Parameters) (A : Finset Site) (n : ℕ) (u : ℝ) :
    AMM.auxiliaryTrace q A n u =
      ∫⁻ x, auxiliaryKernel q.geometry A n (3*u) x x ∂singlePosition q.geometry :=
  lintegral_position_one q.geometry (fun x => auxiliaryKernel q.geometry A n (3*u) x x)

theorem auxiliaryFieldKernel_zero (g : Geometry) (A : Finset Site) (n : ℕ)
    (u : ℝ) (x y : R3) :
    auxiliaryFieldKernel g A n u (fun _ => 0) x y = auxiliaryKernel g A n (3*u) x y := by
  have ht (w : Path 1) : timePotential (fun _ => 0) w = 0 := by
    simp [timePotential]
  simp [auxiliaryFieldKernel, ht, auxiliaryKernel]

end SFLean.Full.W.AMM34
