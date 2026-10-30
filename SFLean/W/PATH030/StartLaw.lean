module

public import SFLean.W.PATH030.Geometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.PATH030
open SFLean.Full.Defs.Paths SFLean.Full.Winding

def intervalLaw (L : Length) : Measure ℝ :=
  (MeasureTheory.volume : Measure ℝ).restrict (Ico 0 L.val)

def cubeLaw (L : Length) : Measure R3 :=
  euclideanLebesgue.restrict {x | ∀ c, x c ∈ Ico 0 L.val}

def reflectedPoint (L : Length) (S : SignedPermutation) (x : R3) : R3 :=
  WithLp.toLp 2 (fun c => if S.2 c then L.val - x (S.1 c) else x (S.1 c))

def reflectedStart (N : ℕ) (L : Length) (S : SignedPermutation) (X : Start N) : Start N :=
  fun i => reflectedPoint L S (X i)

theorem measurable_cube (L : Length) :
    MeasurableSet {x : R3 | ∀ c, x c ∈ Ico 0 L.val} := by
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro c
  exact measurableSet_Ico.preimage (by fun_prop)

theorem interval_reflection (L : Length) :
    MeasurePreserving (fun x : ℝ => L.val - x) (intervalLaw L) (intervalLaw L) := by
  have h := ((MeasureTheory.volume : Measure ℝ).measurePreserving_sub_left L.val).restrict_preimage
    (measurableSet_Ico (a := 0) (b := L.val))
  have he : (fun x : ℝ => L.val - x) ⁻¹' Ico 0 L.val = Ioc 0 L.val := by
    ext x
    simp only [mem_preimage, mem_Ico, mem_Ioc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  simpa only [he, ← restrict_Ico_eq_restrict_Ioc, intervalLaw] using h

theorem cube_toLp (L : Length) :
    MeasurePreserving (WithLp.toLp 2 : (Fin 3 → ℝ) → R3)
      (Measure.pi (fun _ : Fin 3 => intervalLaw L)) (cubeLaw L) := by
  have h := (PiLp.volume_preserving_toLp (Fin 3)).restrict_preimage (measurable_cube L)
  have he : (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) ⁻¹'
      {x : R3 | ∀ c, x c ∈ Ico 0 L.val} = univ.pi (fun _ => Ico 0 L.val) := by
    ext x
    simp
  have hv : euclideanLebesgue = (MeasureTheory.volume : Measure R3) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume
  simpa only [he, MeasureTheory.volume_pi, Measure.restrict_pi_pi, intervalLaw,
    cubeLaw, hv] using h

theorem reflectedPoint_preserving (L : Length) (S : SignedPermutation) :
    MeasurePreserving (reflectedPoint L S) (cubeLaw L) (cubeLaw L) := by
  let : SigmaFinite (intervalLaw L) := by unfold intervalLaw; infer_instance
  let μ := Measure.pi (fun _ : Fin 3 => intervalLaw L)
  have hp : MeasurePreserving (fun x : Fin 3 → ℝ => fun c => x (S.1 c)) μ μ := by
    exact MeasurePreserving.symm (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) S.1)
      (measurePreserving_piCongrLeft (fun _ : Fin 3 => intervalLaw L) S.1)
  have hs : MeasurePreserving
      (fun x : Fin 3 → ℝ => fun c => if S.2 c then L.val - x c else x c) μ μ := by
    apply measurePreserving_pi (fun _ : Fin 3 => intervalLaw L) (fun _ : Fin 3 => intervalLaw L)
      (f := fun c x => if S.2 c then L.val - x else x)
    intro c
    cases S.2 c
    · exact MeasurePreserving.id _
    · exact interval_reflection L
  have ht : MeasurePreserving (WithLp.ofLp : R3 → Fin 3 → ℝ) (cubeLaw L) μ := by
    exact MeasurePreserving.symm (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) (cube_toLp L)
  exact (cube_toLp L).comp (hs.comp (hp.comp ht))

theorem startLaw_pi (N : ℕ) (L : Length) :
    startLaw N L = Measure.pi (fun _ : Fin N => cubeLaw L) := by
  let : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  unfold startLaw configurationLebesgue fundamentalCube cubeLaw
  have he : {X : Start N | ∀ i c, X i c ∈ Ico 0 L.val} =
      univ.pi (fun _ : Fin N => {x : R3 | ∀ c, x c ∈ Ico 0 L.val}) := by
    ext X
    simp
  rw [he, Measure.restrict_pi_pi]

theorem reflectedStart_preserving (N : ℕ) (L : Length) (S : SignedPermutation) :
    MeasurePreserving (reflectedStart N L S) (startLaw N L) (startLaw N L) := by
  let : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  let : SigmaFinite (cubeLaw L) := by unfold cubeLaw; infer_instance
  rw [startLaw_pi]
  exact measurePreserving_pi _ _ (fun _ => reflectedPoint_preserving L S)

theorem project_reflectedStart (N : ℕ) (L : Length) (S : SignedPermutation)
    (X : Start N) :
    projectConfiguration N L (reflectedStart N L S X) =
      projectConfiguration N L (fun i => signedAction S (X i)) := by
  funext i c
  change ((if S.2 c then L.val - X i (S.1 c) else X i (S.1 c) : ℝ) : AddCircle L.val) =
    (((if S.2 c then -1 else 1 : ℝ) * X i (S.1 c) : ℝ) : AddCircle L.val)
  cases S.2 c <;> simp

end SFLean.Full.W.PATH030
