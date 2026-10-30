module

public import SFLean.Full.Area.RotationNodes
public import Mathlib.Probability.ProductMeasure

@[expose] public section

noncomputable section

open MeasureTheory
open SFLean.Full.Defs.Paths SFLean.Full.Area

namespace SFLean.Full.W.ARW036

/-- Exchanging the two coordinate indices preserves a product of one fixed law. -/
theorem infinitePi_map_transpose {I J X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : I => Measure.infinitePi (fun _ : J => μ))).map
      (fun f j i => f i j) =
    Measure.infinitePi (fun _ : J => Measure.infinitePi (fun _ : I => μ)) := by
  change (Measure.infinitePi (fun _ : I => Measure.infinitePi (fun _ : J => μ))).map
    ((MeasurableEquiv.curry J I X) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : J × I => X) (Equiv.prodComm I J)) ∘
      (MeasurableEquiv.curry I J X).symm) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.infinitePi_map_curry_symm,
    Measure.infinitePi_map_piCongrLeft (fun _ : J × I => μ),
    Measure.infinitePi_map_curry (fun (_ : J) (_ : I) => μ)]

/-- Group scalar coefficients with the same series index into a spatial vector. -/
def coefficientEquiv : Noise3 ≃ᵐ (Index → R3) where
  toFun := coefficient
  invFun := fun z i j => z j i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := by
    change Measurable (fun ξ : Noise3 => fun j : Index =>
      WithLp.toLp 2 (fun i => ξ i j))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : Index → R3 => fun i j => z j i)
    fun_prop

/-- The grouped coefficients have the product law of standard spatial Gaussians. -/
theorem coefficientEquiv_measurePreserving :
    MeasurePreserving coefficientEquiv noise3Law
      (Measure.infinitePi (fun _ : Index => standardVectorLaw)) := by
  refine ⟨coefficientEquiv.measurable, ?_⟩
  change noise3Law.map
    ((fun z : Index → Fin 3 → ℝ => fun j => WithLp.toLp 2 (z j)) ∘
      (fun ξ : Noise3 => fun j i => ξ i j)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop)]
  have hflip : noise3Law.map (fun ξ : Noise3 => fun j i => ξ i j) =
      Measure.infinitePi (fun _ : Index =>
        Measure.pi (fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 1)) := by
    unfold noise3Law noiseLaw
    simpa only [Measure.infinitePi_eq_pi] using
      (infinitePi_map_transpose (I := Fin 3) (J := Index)
        (ProbabilityTheory.gaussianReal 0 1))
  rw [hflip, Measure.infinitePi_map_pi _ (by fun_prop)]
  rfl

/-- Orthogonal invariance of each Gaussian block gives invariance of all coefficients. -/
theorem CoefficientRotationStatement_holds :
    SFLean.Full.Area.CoefficientRotationStatement := by
  intro hGaussian Q
  let : IsProbabilityMeasure standardVectorLaw := by
    unfold standardVectorLaw
    infer_instance
  have hblocks : MeasurePreserving (fun z : Index → R3 => fun j => Q (z j))
      (Measure.infinitePi (fun _ : Index => standardVectorLaw))
      (Measure.infinitePi (fun _ : Index => standardVectorLaw)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ => (hGaussian Q).measurable)]
    simp only [(hGaussian Q).map_eq]
  exact (MeasurePreserving.symm coefficientEquiv coefficientEquiv_measurePreserving).comp
    (hblocks.comp coefficientEquiv_measurePreserving)

end SFLean.Full.W.ARW036
