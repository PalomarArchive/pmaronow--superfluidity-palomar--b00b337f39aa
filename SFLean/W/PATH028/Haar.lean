module

public import SFLean.W.PATH028.Geometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.PATH028
open SFLean.Full.Defs.Paths SFLean.Full.Winding

abbrev realLebesgue : Measure ℝ := MeasureTheory.volume

abbrev circleLebesgue (L : Length) : Measure (AddCircle L.val) :=
  letI : Fact (0 < L.val) := ⟨L.property⟩
  MeasureTheory.volume

theorem project_preserving (L : Length) :
    MeasurePreserving (project L)
      (euclideanLebesgue.restrict {x : R3 | ∀ c, x c ∈ Ico 0 L.val})
      (Measure.pi (fun _ : Fin 3 => circleLebesgue L)) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  have hc : MeasurePreserving (fun x : ℝ => (x : AddCircle L.val))
      (realLebesgue.restrict (Ico 0 L.val)) (circleLebesgue L) := by
    simpa only [realLebesgue, circleLebesgue, restrict_Ico_eq_restrict_Ioc, zero_add] using
      AddCircle.measurePreserving_mk L.val 0
  have hp := measurePreserving_pi (fun _ : Fin 3 => realLebesgue.restrict (Ico 0 L.val))
    (fun _ : Fin 3 => circleLebesgue L) (fun _ => hc)
  have he : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) euclideanLebesgue
      (Measure.pi (fun _ : Fin 3 => realLebesgue)) := by
    simpa only [euclideanLebesgue, OrthonormalBasis.addHaar_eq_volume, realLebesgue,
      volume_pi] using PiLp.volume_preserving_ofLp (Fin 3)
  have hr := he.restrict_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico) :
      MeasurableSet (univ.pi (fun _ : Fin 3 => Ico (0 : ℝ) L.val)))
  rw [Measure.restrict_pi_pi] at hr
  convert hp.comp hr using 1
  · rfl
  · congr 1
    ext x
    simp

theorem torusLebesgue_eq_pi (N : ℕ) (L : Length) :
    torusLebesgue N L =
      Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin 3 => circleLebesgue L)) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  let : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  have hp := measurePreserving_pi
    (fun _ : Fin N => euclideanLebesgue.restrict {x : R3 | ∀ c, x c ∈ Ico 0 L.val})
    (fun _ : Fin N => Measure.pi (fun _ : Fin 3 => circleLebesgue L))
    (fun _ => project_preserving L)
  have hs : fundamentalCube N L =
      univ.pi (fun _ : Fin N => {x : R3 | ∀ c, x c ∈ Ico 0 L.val}) := by
    ext X
    simp [fundamentalCube]
  rw [torusLebesgue, startLaw, configurationLebesgue, hs, Measure.restrict_pi_pi]
  exact hp.map_eq

theorem translate_preserving (N : ℕ) (L : Length) (v : R3) :
    MeasurePreserving (translate N L v) (torusLebesgue N L) (torusLebesgue N L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  rw [torusLebesgue_eq_pi]
  exact measurePreserving_pi _ _ (fun _ : Fin N =>
    measurePreserving_pi _ _ (fun c : Fin 3 =>
      measurePreserving_add_right (circleLebesgue L) (v c : AddCircle L.val)))

theorem TranslationPreservingStatement_holds : TranslationPreservingStatement := by
  intro N L a v
  have hp := (translate_preserving N L v).restrict_preimage
    (isOpen_allowed N L a).measurableSet
  have hs : translate N L v ⁻¹' allowed N L a = allowed N L a := by
    ext X
    exact allowed_translate N L a v X
  rwa [hs] at hp

end SFLean.Full.W.PATH028
