module

public import SFLean.W.OPX003.TorusFourier
public import SFLean.W.OPW043.MinmaxComparison

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.OPX003

open SFLean.Full.Operators

theorem TorusFreeLevelComparisonStatement_holds :
    SFLean.Full.Operators.TorusFreeLevelComparisonStatement := by
  intro N _ L a e he k
  let s : TorusJet N L →ₗ[ℂ] TorusL2 N L :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => TorusL2 N L) none).toLinearMap
  let F : TorusJet N L →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi fun i =>
    (innerSL ℂ (normalizedCharacter N L (e i.val))).toLinearMap.comp
      ((OPW007.scalarTransport N L).toLinearMap.comp s)
  apply OPW043.minmax_ge_of_finite_coordinates s _ kinetic k _ F
    (OPW007.TorusScalarInjectiveStatement_holds N L a)
  intro u hu hz
  apply torus_fourier_tail e he k u hu
  intro i hi
  exact congrFun hz (⟨i, hi⟩ : Fin k)

end SFLean.Full.W.OPX003
