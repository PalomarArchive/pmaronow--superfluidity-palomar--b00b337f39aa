module

public import SFLean.W.NIX022.FourierBasics
public import SFLean.Full.Operators.Fix.Reuse.OPW064.Minmax
public import SFLean.W.OPW033.Enumeration

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX022
open SFLean.Full.Operators
open SFLean.Full.Operators.Fix.Reuse
open SFLean.Full.Normal

theorem one_closed (L : Length) (a : ℝ) : IsClosedForm (torusFormDomain 1 L a) kinetic :=
  kineticClosedTransfer (torusSmoothJets 1 L a)
    (OPW005.TorusTestLinearityStatement_holds 1 L a)
    (OPW007.TorusScalarInjectiveStatement_holds 1 L a)

theorem one_eigenfamily (L : Length) (a : ℝ) (e : ℕ ≃ (Direction 1 → ℤ))
    (he : Monotone (fun r => freeTorusEnergy 1 L (e r))) :
    IsEigenfamily (torusFormDomain 1 L a) kineticPair
      (fun r => freeTorusEnergy 1 L (e r)) (fun r => normalizedJet L (e r)) := by
  have henergy (k : Direction 1 → ℤ) :
      OAI.HardSphere.fourierEnergy 1 L k = freeTorusEnergy 1 L k := by
    simp only [OAI.HardSphere.fourierEnergy, freeTorusEnergy, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hrange : range (fun r => scalar (normalizedJet L (e r))) =
      range (fun k => scalar (normalizedJet L k)) :=
    e.surjective.range_comp (fun k : Direction 1 → ℤ => scalar (normalizedJet L k))
  have hd : (Submodule.span ℂ (range (fun r => scalar (normalizedJet L (e r))))).topologicalClosure = ⊤ := by
    rw [hrange]
    exact normalizedJet_dense L
  refine ⟨fun r => normalizedJet_mem L a (e r),
    (normalizedJet_orthonormal L).comp e e.injective, ?_, he, ?_⟩
  · have hi : Submodule.span ℂ (range (fun r => scalar (normalizedJet L (e r)))) ≤
        Submodule.span ℂ (scalar '' torusFormDomain 1 L a) := by
      apply Submodule.span_mono
      rintro _ ⟨r, rfl⟩
      exact ⟨normalizedJet L (e r), normalizedJet_mem L a (e r), rfl⟩
    apply le_antisymm
    · exact Submodule.topologicalClosure_mono hi
    · rw [hd]
      exact le_top
  · intro r v hv
    simpa only [henergy] using normalizedJet_pair L a (e r) v hv

theorem one_levels (L : Length) (a : ℝ) (e : ℕ ≃ (Direction 1 → ℤ))
    (he : Monotone (fun r => freeTorusEnergy 1 L (e r))) (r : ℕ) :
    minmax scalar (torusFormDomain 1 L a) kinetic r = (freeTorusEnergy 1 L (e r) : EReal) :=
  OPW064.MinmaxCharacterizationStatement_holds _ _ _ _ _ (one_closed L a)
    (kineticPairLaws _) (one_eigenfamily L a e he) r

def oneFrequencyEquiv : (Direction 1 → ℤ) ≃ (Fin 3 → ℤ) where
  toFun k c := k (0, c)
  invFun k p := k p.2
  left_inv k := by
    funext p
    exact congrArg k (Prod.ext (Subsingleton.elim (0 : Fin 1) p.1) rfl)
  right_inv _ := rfl

theorem one_energy (L : Length) (k : Direction 1 → ℤ) :
    freeTorusEnergy 1 L k = ‖momentum L (oneFrequencyEquiv k)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [freeTorusEnergy, Fintype.sum_prod_type, Fin.sum_univ_one, momentum,
    oneFrequencyEquiv, Equiv.coe_fn_mk, Real.norm_eq_abs, sq_abs,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem OneParticleHeatStatement_holds : SFLean.Full.Normal.OneParticleHeatStatement := by
  intro L a β _ha _hβ
  obtain ⟨e, he⟩ := SFLean.Full.W.OPW033.FreeTorusEnumerationStatement_holds 1 (by norm_num) L
  change heatSum scalar (torusFormDomain 1 L a) kinetic β = freeHeat L β
  unfold heatSum
  simp_rw [one_levels L a e he, heatWeight]
  simp only [EReal.coe_ne_top, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe]
  rw [e.tsum_eq (fun k => ENNReal.ofReal (Real.exp (-β * freeTorusEnergy 1 L k)))]
  unfold freeHeat
  rw [← oneFrequencyEquiv.tsum_eq
    (fun k => ENNReal.ofReal (Real.exp (-β * ‖momentum L k‖ ^ 2)))]
  apply tsum_congr
  intro k
  rw [one_energy]

end SFLean.Full.W.NIX022
