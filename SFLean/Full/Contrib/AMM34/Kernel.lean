module

public import SFLean.Full.Contrib.AMM.TraceLeaves

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.AMM34
open SFLean.Full.Defs.Paths (R3)
open SFLean.Full.Thermal.Slab

def singlePosition (g : Geometry) : Measure R3 :=
  match g with
  | .torus L => SFLean.Full.Defs.Paths.euclideanLebesgue.restrict
      {x | ∀ c : Fin 3, x c ∈ Ico 0 L.val}
  | .container _ => SFLean.Full.Defs.Paths.euclideanLebesgue

def AuxiliarySemigroupStatement : Prop :=
  ∀ a : AMM.Application, a.Valid → ∀ n : ℕ,
    ∀ u v : ℝ, 0 < u → 0 < v → ∀ x y : R3,
      (∫⁻ z, auxiliaryKernel (SUPT.native a.q).geometry (AMM.sites a.q a.A) n
          (3*u) x z *
        auxiliaryKernel (SUPT.native a.q).geometry (AMM.sites a.q a.A) n
          (3*v) z y ∂singlePosition (SUPT.native a.q).geometry) =
      auxiliaryKernel (SUPT.native a.q).geometry (AMM.sites a.q a.A) n
        (3*(u+v)) x y

end SFLean.Full.Contrib.AMM34
