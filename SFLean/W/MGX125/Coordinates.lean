module

public import SFLean.Full.Magnetic.WeightedTraceNodes
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX125

open SFLean.Full.Defs SFLean.Full.Magnetic

def startEquiv (N : ℕ) : Paths.Start N ≃ᵐ Operators.Ambient N where
  toFun := startAmbient
  invFun := ambientStart
  left_inv X := by ext i c; rfl
  right_inv X := by ext d; rfl
  measurable_toFun := by
    change Measurable (startAmbient (N := N))
    unfold startAmbient
    fun_prop
  measurable_invFun := by
    change Measurable (ambientStart (N := N))
    unfold ambientStart Operators.position
    fun_prop

theorem startAmbient_preserving (N : ℕ) :
    MeasurePreserving (startAmbient (N := N)) (Paths.configurationLebesgue N)
      (Operators.ambientLaw N) := by
  letI : SigmaFinite Paths.euclideanLebesgue := by
    unfold Paths.euclideanLebesgue
    infer_instance
  letI : SigmaFinite Operators.realLebesgue := by
    unfold Operators.realLebesgue
    infer_instance
  let f : Paths.Start N → Fin N → Fin 3 → ℝ := fun X i c => X i c
  have hcomponent : MeasurePreserving (fun x : Paths.R3 => fun c => x c)
      Paths.euclideanLebesgue (Measure.pi fun _ : Fin 3 => Operators.realLebesgue) := by
    simpa only [Paths.euclideanLebesgue, Operators.realLebesgue,
      OrthonormalBasis.addHaar_eq_volume, volume_pi] using PiLp.volume_preserving_ofLp (Fin 3)
  have hf : MeasurePreserving f (Paths.configurationLebesgue N)
      (Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin 3 => Operators.realLebesgue) :=
    measurePreserving_pi _ _ (fun _ => hcomponent)
  let flat : (Fin N → Fin 3 → ℝ) → Operators.Direction N → ℝ :=
    fun X d => X d.1 d.2
  have hflat : MeasurePreserving flat
      (Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin 3 => Operators.realLebesgue)
      (Measure.pi fun _ : Operators.Direction N => Operators.realLebesgue) := by
    letI : SigmaFinite Operators.realLebesgue := by
      unfold Operators.realLebesgue
      infer_instance
    refine ⟨by unfold flat; fun_prop, ?_⟩
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply (by unfold flat; fun_prop)
      (MeasurableSet.pi countable_univ fun d _ => hs d)]
    have he : flat ⁻¹' Set.pi univ s =
        Set.pi univ (fun i : Fin N => Set.pi univ (fun c : Fin 3 => s (i,c))) := by
      ext X
      simp only [flat, mem_preimage, mem_univ_pi, Prod.forall]
    rw [he, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun d => Operators.realLebesgue (s d))).symm
  have hto : MeasurePreserving (WithLp.toLp 2 :
      (Operators.Direction N → ℝ) → Operators.Ambient N)
      (Measure.pi fun _ : Operators.Direction N => Operators.realLebesgue)
      (Operators.ambientLaw N) := by
    simpa only [Operators.ambientLaw, Operators.realLebesgue,
      OrthonormalBasis.addHaar_eq_volume, volume_pi] using
        PiLp.volume_preserving_toLp (Operators.Direction N)
  exact hto.comp (hflat.comp hf)

end SFLean.Full.W.MGX125
