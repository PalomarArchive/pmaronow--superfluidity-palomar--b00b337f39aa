module

public import SFLean.W.NIX002.Integer
public import SFLean.W.PATH029.SignedBridge
public import SFLean.W.PATH030.RawLaw
public import SFLean.W.PATH031.Signed
public import SFLean.W.PATH010.Representative
public import SFLean.W.PATH013.Domains
public import Mathlib.Algebra.Ring.Int.Units

@[expose] public section

noncomputable section
open MeasureTheory

namespace SFLean.Full.W.NIX002
open SFLean.Full.Defs.Paths SFLean.Full.Winding

theorem integer_winding_measurable (N : ℕ) (L : Length) :
    Measurable (SFLean.Full.Normal.integerWinding N L) := by
  apply Measurable.of_eval
  intro c
  exact ((by fun_prop : Measurable (fun v : R3 => v c)).comp
    (winding_measurable N L)).floor

theorem integerPart_signed_integerVector (σ : Equiv.Perm (Fin 3))
    (u : Fin 3 → ℤˣ) (k : Fin 3 → ℤ) :
    SFLean.Full.Normal.integerPart
      (signedAction (σ, fun i => decide (u i = -1)) (integerVector k)) =
      fun i => (u i : ℤ) * k (σ i) := by
  funext i
  rcases Int.units_eq_one_or (u i) with hi | hi <;>
    simp [SFLean.Full.Normal.integerPart, signedAction, integerVector, hi, ← Int.cast_neg]

theorem physical_integer_symmetry (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → ℤˣ) :
    (bose N L a β).map
      (fun x i => (u i : ℤ) * SFLean.Full.Normal.integerWinding N L x (σ i)) =
      (bose N L a β).map (SFLean.Full.Normal.integerWinding N L) := by
  classical
  let S : SignedPermutation := (σ, fun i => decide (u i = -1))
  have hS := (PATH031.signedSample_continuous N L S).measurable
  have hinv : (bose N L a β).map (signedSample N L S) = bose N L a β := by
    unfold bose
    rw [Measure.map_smul _ hS.aemeasurable,
      PATH030.SignedRawLawStatement_holds PATH029.SignedBridgeStatement_holds
        PATH010.BridgeRepresentativeStatement_holds PATH013.DomainMeasurableStatement_holds]
  have heq : (SFLean.Full.Normal.integerWinding N L ∘ signedSample N L S) =ᵐ[bose N L a β]
      (fun x i => (u i : ℤ) * SFLean.Full.Normal.integerWinding N L x (σ i)) := by
    filter_upwards [IntegerWindingStatement_holds N L a β] with x hx
    change SFLean.Full.Normal.integerPart (winding N L (signedSample N L S x)) = _
    rw [PATH031.WindingSignedStatement_holds lift_exists lift_displacement_unique, hx]
    exact integerPart_signed_integerVector σ u _
  calc
    _ = (bose N L a β).map
        (SFLean.Full.Normal.integerWinding N L ∘ signedSample N L S) :=
      Measure.map_congr heq.symm
    _ = ((bose N L a β).map (signedSample N L S)).map
        (SFLean.Full.Normal.integerWinding N L) :=
      (Measure.map_map (integer_winding_measurable N L) hS).symm
    _ = _ := by rw [hinv]

theorem L4SymmetryStatement_holds (C : SFLean.Full.Normal.CycleMap) :
    SFLean.Full.Normal.L4SymmetryStatement C := by
  intro N L a β _hstd σ u
  let l := SFLean.Full.Normal.lengthOfReal L
  let b := SFLean.Full.Normal.durationOfReal β
  let w := fun x => SFLean.Full.Normal.integerWinding N l
    (SFLean.Full.Normal.decode N l x)
  have hw : Measurable w :=
    (integer_winding_measurable N l).comp (SFLean.Full.Normal.decode_measurable N l)
  have hu : Measurable (fun x i => (u i : ℤ) * w x (σ i)) := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.mul ((measurable_pi_apply (σ i)).comp hw)
  change ((bose N l a b).map (SFLean.Full.Normal.embed N l)).map
      (fun x i => (u i : ℤ) * w x (σ i)) =
    ((bose N l a b).map (SFLean.Full.Normal.embed N l)).map w
  rw [Measure.map_map hu (SFLean.Full.Normal.embed_measurable N l),
    Measure.map_map hw (SFLean.Full.Normal.embed_measurable N l)]
  simpa only [Function.comp_def, w, SFLean.Full.Normal.decode_embed] using
    physical_integer_symmetry N l a b σ u

end SFLean.Full.W.NIX002
