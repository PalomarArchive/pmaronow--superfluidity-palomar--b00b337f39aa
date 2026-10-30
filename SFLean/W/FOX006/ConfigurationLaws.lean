module

public import SFLean.Full.Operators.Fix.Paths
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.FOX006
open SFLean.Full.Operators SFLean.Full.Operators.Fix

def startFlatEquiv (N : ℕ) : Defs.Paths.Start N ≃ᵐ (Direction N → ℝ) where
  toFun X p := X p.1 p.2
  invFun X i := WithLp.toLp 2 (fun c => X (i, c))
  left_inv X := by rfl
  right_inv X := by rfl
  measurable_toFun := by
    change Measurable (fun X : Defs.Paths.Start N => fun p : Direction N => X p.1 p.2)
    fun_prop
  measurable_invFun := by
    change Measurable (fun X : Direction N → ℝ => fun i : Fin N =>
      WithLp.toLp 2 (fun c : Fin 3 => X (i,c)))
    fun_prop

theorem startFlat_preserving (N : ℕ) :
    MeasurePreserving (startFlatEquiv N) (Defs.Paths.configurationLebesgue N)
      (Measure.pi (fun _ : Direction N => realLebesgue)) := by
  have hreal : realLebesgue = (MeasureSpace.volume : Measure ℝ) :=
    (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume
  have he : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ))
      Defs.Paths.euclideanLebesgue (Measure.pi (fun _ : Fin 3 => realLebesgue)) := by
    simpa only [Defs.Paths.euclideanLebesgue, OrthonormalBasis.addHaar_eq_volume,
      hreal, volume_pi] using PiLp.volume_preserving_ofLp (Fin 3)
  let : SigmaFinite Defs.Paths.euclideanLebesgue := by
    unfold Defs.Paths.euclideanLebesgue
    infer_instance
  let : SigmaFinite realLebesgue := by rw [hreal]; infer_instance
  refine ⟨(startFlatEquiv N).measurable, ?_⟩
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (startFlatEquiv N).measurable (.univ_pi hs)]
  have hpre : startFlatEquiv N ⁻¹' univ.pi s =
      univ.pi (fun i : Fin N => WithLp.ofLp ⁻¹' univ.pi (fun c : Fin 3 => s (i,c))) := by
    ext X
    simp only [mem_preimage, mem_univ_pi, startFlatEquiv, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, Prod.forall]
  rw [hpre, Defs.Paths.configurationLebesgue, Measure.pi_pi]
  have hb (i : Fin N) : Defs.Paths.euclideanLebesgue
      (WithLp.ofLp ⁻¹' univ.pi (fun c : Fin 3 => s (i,c))) =
      ∏ c : Fin 3, realLebesgue (s (i,c)) := by
    rw [he.measure_preimage (MeasurableSet.univ_pi (fun c => hs (i,c))).nullMeasurableSet,
      Measure.pi_pi]
  simp_rw [hb]
  exact (Finset.prod_product' _ _ _).symm

theorem configurationStart_preserving (N : ℕ) :
    MeasurePreserving (@configurationStart N) (ambientLaw N)
      (Defs.Paths.configurationLebesgue N) := by
  have hamb : ambientLaw N = (MeasureSpace.volume : Measure (Ambient N)) :=
    (EuclideanSpace.basisFun (Direction N) ℝ).addHaar_eq_volume
  have hreal : realLebesgue = (MeasureSpace.volume : Measure ℝ) :=
    (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume
  have he : MeasurePreserving (@WithLp.ofLp 2 (Direction N → ℝ))
      (ambientLaw N) (Measure.pi (fun _ : Direction N => realLebesgue)) := by
    simpa only [hamb, hreal, volume_pi] using PiLp.volume_preserving_ofLp (Direction N)
  exact ((startFlat_preserving N).symm (startFlatEquiv N)).comp he

end SFLean.Full.W.FOX006
