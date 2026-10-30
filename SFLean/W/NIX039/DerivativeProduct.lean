module

public import SFLean.W.NIX039.Regularity
public import OAI.Analysis.HardSphere.Geometry.CoordinateLineConsSucc

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX039
open SFLean.Full.Operators SFLean.Full.Normal

def tailCoefficient {n : ℕ} {L : Length} (f : Configuration n L → ℂ)
    (p : Direction (n + 1)) (X : Configuration n L) : ℂ :=
  Fin.cases 0 (fun i => torusDerivative n L f (i, p.2) X) p.1

theorem tailConfiguration_insert {n : ℕ} {L : Length} (X : Configuration n L)
    (y : Torus L) : tailConfiguration (insert X y) = X := by rfl

theorem tail_translate_zero {n : ℕ} {L : Length} (X : Configuration n L)
    (y : Torus L) (c : Fin 3) (t : ℝ) :
    tailConfiguration (translate (0, c) t (insert X y)) = X := by
  funext i d
  simp [SFLean.Full.Normal.tailConfiguration, translate, OAI.HardSphere.coordinateLine,
    SFLean.Full.Normal.insert, Pi.single_apply]

theorem tail_translate_succ {n : ℕ} {L : Length} (X : Configuration n L)
    (y : Torus L) (i : Fin n) (c : Fin 3) (t : ℝ) :
    tailConfiguration (translate (i.succ, c) t (insert X y)) = translate (i, c) t X := by
  change Fin.tail (OAI.HardSphere.coordinateLine (Fin.cons y X) (i.succ, c)
    (t : AddCircle L.val)) = _
  rw [OAI.HardSphere.coordinateLine_cons_succ, Fin.tail_cons]
  rfl

theorem hasDerivAt_tail_translate {n : ℕ} {L : Length}
    {f : Configuration n L → ℂ} {X : Configuration n L}
    (hf : DifferentiableAt ℝ (fun Z => f (project n L Z)) (representative n L X))
    (y : Torus L) (p : Direction (n + 1)) :
    HasDerivAt (fun t => f (tailConfiguration (translate p t (insert X y))))
      (tailCoefficient f p X) 0 := by
  rcases p with ⟨i, c⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [tail_translate_zero, tailCoefficient, Fin.cases_zero] using
      hasDerivAt_const (0 : ℝ) (f X)
  · simpa only [tail_translate_succ, tailCoefficient, Fin.cases_succ] using
      hasDerivAt_translate hf (j, c)

theorem massRoot_mul_orbitalFunction (hm : OrbitalMassStatement)
    (n : ℕ) (L : Length) (a : ℝ) (ha : 0 < a) (he : exclusion n L a < 1)
    (Z : Configuration (n + 1) L) :
    (Real.sqrt (orbitalMass n L a (tailConfiguration Z)) : ℂ) *
      orbitalFunction n L a Z = rawFunction n L a Z := by
  have hp : 0 < orbitalMass n L a (tailConfiguration Z) :=
    (sub_pos.2 he).trans_le (hm n L a ha he _).2.1
  have hs := (Real.sqrt_pos.2 hp).ne'
  change ((Real.sqrt (orbitalMass n L a (tailConfiguration Z)) : ℝ) : ℂ) *
    ((rawOrbital n L a (tailConfiguration Z) (Z 0) /
      Real.sqrt (orbitalMass n L a (tailConfiguration Z)) : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hs]
  rfl

theorem raw_derivative_product (hm : OrbitalMassStatement)
    (n : ℕ) (L : Length) (a : ℝ) (ha : 0 < a) (he : exclusion n L a < 1)
    (X : Configuration n L) (y : Torus L)
    (hroot : DifferentiableAt ℝ
      (fun Z => (Real.sqrt (orbitalMass n L a (project n L Z)) : ℂ)) (representative n L X))
    (hraw : DifferentiableAt ℝ (fun Z => rawFunction n L a (project (n + 1) L Z))
      (representative (n + 1) L (insert X y)))
    (horb : DifferentiableAt ℝ (fun Z => orbitalFunction n L a (project (n + 1) L Z))
      (representative (n + 1) L (insert X y)))
    (p : Direction (n + 1)) :
    torusDerivative (n + 1) L (rawFunction n L a) p (insert X y) =
      tailCoefficient (fun X => (Real.sqrt (orbitalMass n L a X) : ℂ)) p X *
        (orbital n L a X y : ℂ) +
      (Real.sqrt (orbitalMass n L a X) : ℂ) *
        torusDerivative (n + 1) L (orbitalFunction n L a) p (insert X y) := by
  have hs := hasDerivAt_tail_translate
    (f := fun X : Configuration n L => (Real.sqrt (orbitalMass n L a X) : ℂ))
    (X := X) hroot y p
  have ho := hasDerivAt_translate horb p
  have hr := hasDerivAt_translate hraw p
  have hp := hs.mul ho
  change HasDerivAt (fun t => (Real.sqrt (orbitalMass n L a
      (tailConfiguration (translate p t (insert X y)))) : ℂ) *
      orbitalFunction n L a (translate p t (insert X y))) _ (0 : ℝ) at hp
  have heq : (fun t => (Real.sqrt (orbitalMass n L a
      (tailConfiguration (translate p t (insert X y)))) : ℂ) *
      orbitalFunction n L a (translate p t (insert X y))) =
      (fun t => rawFunction n L a (translate p t (insert X y))) :=
    funext fun t => massRoot_mul_orbitalFunction hm n L a ha he _
  rw [heq] at hp
  have ht := hr.unique hp
  simpa only [translate, OAI.HardSphere.coordinateLine, AddCircle.coe_zero,
    Pi.single_zero, add_zero, orbitalFunction_insert, tailConfiguration_insert] using! ht

end SFLean.Full.W.NIX039
