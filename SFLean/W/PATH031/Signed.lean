module

public import SFLean.Full.Winding.MomentNodes

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.PATH031

open SFLean.Full.Defs.Paths SFLean.Full.Winding

lemma signedAction_continuous (S : SignedPermutation) : Continuous (signedAction S) := by
  unfold signedAction
  fun_prop

lemma signedAction_sub (S : SignedPermutation) (x y : R3) :
    signedAction S (x - y) = signedAction S x - signedAction S y := by
  ext c
  simp [signedAction, mul_sub]

lemma signedAction_smul (S : SignedPermutation) (r : ℝ) (x : R3) :
    signedAction S (r • x) = r • signedAction S x := by
  ext c
  simp [signedAction, mul_left_comm]

lemma signedAction_sum (S : SignedPermutation) {ι : Type*} (t : Finset ι) (f : ι → R3) :
    signedAction S (∑ i ∈ t, f i) = ∑ i ∈ t, signedAction S (f i) := by
  ext c
  simp [signedAction, Finset.mul_sum]

theorem WindingSignedStatement_holds : SFLean.Full.Winding.WindingSignedStatement := by
  intro hex huniq N L S s
  have hdisp (i : Fin N) :
      displacement L (particlePath N L (signedSample N L S s).2 i) =
        signedAction S (displacement L (particlePath N L s.2 i)) := by
    let x := particlePath N L s.2 i
    let y := particlePath N L (signedSample N L S s).2 i
    obtain ⟨z, hz⟩ := hex L x
    let zS : C(Time, R3) := ⟨fun t => signedAction S (z t),
      (signedAction_continuous S).comp z.continuous⟩
    have hzS : isLift L y zS := by
      intro t c
      change (((if S.2 c then -1 else 1 : ℝ) * z t (S.1 c) : ℝ) : AddCircle L.val) =
        if S.2 c then -x t (S.1 c) else x t (S.1 c)
      split_ifs <;> simp [hz t (S.1 c)]
    have hx := huniq L x (liftedPath L x) z (Classical.epsilon_spec ⟨z, hz⟩) hz
    have hy := huniq L y (liftedPath L y) zS (Classical.epsilon_spec ⟨zS, hzS⟩) hzS
    change displacement L y = signedAction S (displacement L x)
    change liftedPath L y oneTime - liftedPath L y zeroTime = _
    rw [hy]
    change signedAction S (z oneTime) - signedAction S (z zeroTime) = _
    rw [← signedAction_sub, ← hx]
    rfl
  unfold winding
  simp_rw [hdisp]
  rw [signedAction_smul, signedAction_sum]

lemma signedSample_continuous (N : ℕ) (L : Length) (S : SignedPermutation) :
    Continuous (signedSample N L S) := by
  apply Continuous.prodMk continuous_fst
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi; intro i
  apply continuous_pi; intro c
  change Continuous (fun p : Sample N L × Time =>
    if S.2 c then -(p.1.2 p.2 i (S.1 c)) else p.1.2 p.2 i (S.1 c))
  split_ifs <;> fun_prop

theorem SignedWindingLawStatement_holds : SFLean.Full.Winding.SignedWindingLawStatement := by
  intro hbridge hrep hdom hraw hex huniq hequiv hdisp hmeas N L a β S
  have hS := (signedSample_continuous N L S).measurable
  have hA := (signedAction_continuous S).measurable
  have hW := hmeas hdisp N L
  have hB : (bose N L a β).map (signedSample N L S) = bose N L a β := by
    unfold bose
    rw [Measure.map_smul _ hS.aemeasurable, hraw hbridge hrep hdom N L a β S]
  unfold windingLaw
  rw [Measure.map_map hA hW]
  have hcomp : signedAction S ∘ winding N L = winding N L ∘ signedSample N L S :=
    funext (fun s => (hequiv hex huniq N L S s).symm)
  rw [hcomp, ← Measure.map_map hW hS, hB]

end SFLean.Full.W.PATH031
