module

public import SFLean.Full.Response.TranslationNodes
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.WRX030

open SFLean.Full.Operators SFLean.Full.Defs

theorem circleLaw_eq_volume (L : Length) :
    letI : Fact (0 < L.val) := ⟨L.property⟩
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  simpa only [circleLaw, realLebesgue, (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume,
    restrict_Ico_eq_restrict_Ioc, zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_eq_volume (N : ℕ) (L : Length) :
    letI : Fact (0 < L.val) := ⟨L.property⟩
    torusLaw N L = (MeasureSpace.volume : Measure (Configuration N L)) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  simp only [torusLaw, circleLaw_eq_volume]
  rfl

theorem translate_measurePreserving (N : ℕ) (L : Length) (z : R3) :
    MeasurePreserving (Paths.translate N L z) (torusLaw N L) (torusLaw N L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  rw [torusLaw_eq_volume]
  have htranslate : Paths.translate N L z =
      (fun X : Configuration N L => (fun _ c => (z c : AddCircle L.val)) + X) := by
    funext X i c
    exact add_comm _ _
  rw [htranslate]
  exact measurePreserving_add_left
    (MeasureSpace.volume : Measure (Configuration N L)) (fun _ c => (z c : AddCircle L.val))

def inverseTranslationMap (N : ℕ) (L : Length) (z : R3) :
    C(Configuration N L, Configuration N L) := by
  refine ⟨Paths.translate N L (-z), continuous_pi fun i => continuous_pi fun c => ?_⟩
  change Continuous (fun X : Configuration N L => X i c + ((-z) c : AddCircle L.val))
  have hcoord : Continuous (fun X : Configuration N L => X i c) :=
    (continuous_apply c).comp (continuous_apply i)
  exact hcoord.add continuous_const

theorem continuous_inverseTranslationMap (N : ℕ) (L : Length) :
    Continuous (inverseTranslationMap N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  refine continuous_pi fun i => continuous_pi fun c => ?_
  change Continuous (fun p : R3 × Configuration N L =>
    p.2 i c + ((-p.1) c : AddCircle L.val))
  have hcoord : Continuous (fun p : R3 × Configuration N L => p.2 i c) :=
    (continuous_apply c).comp ((continuous_apply i).comp continuous_snd)
  exact hcoord.add
    ((AddCircle.continuous_mk' L.val).comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) c).comp continuous_fst.neg))

theorem TranslationContinuityStatement_holds :
    SFLean.Full.Response.TranslationContinuityStatement := by
  intro N L U hrep f
  let : Fact (0 < L.val) := ⟨L.property⟩
  let : BorelSpace (Configuration N L) := Pi.borelSpace
  let : IsFiniteMeasure (torusLaw N L) := by
    rw [torusLaw_eq_volume]
    infer_instance
  have hcont := (continuous_const : Continuous (fun _ : R3 => f)).compMeasurePreservingLp
    (continuous_inverseTranslationMap N L)
    (fun z => translate_measurePreserving N L (-z)) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  apply hcont.congr
  intro z
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving f (translate_measurePreserving N L (-z))).trans
    (hrep z f).symm

end SFLean.Full.W.WRX030
