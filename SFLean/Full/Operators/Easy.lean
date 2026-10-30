module

public import SFLean.Full.Operators.HeatIdentification
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! Short closed leaves and elementary normalization identities. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

section General
variable {J H : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
  [NormedAddCommGroup H]

theorem positiveHeat : PositiveHeatStatement (J := J) (H := H) := by
  intro s D q hfinite t
  have hterm : 0 < heatWeight t (minmax s D q 0) := by
    simp only [heatWeight, ite_eq_right (hfinite 0).2, ite_eq_right (hfinite 0).1]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  exact hterm.trans_le (ENNReal.le_tsum (f := fun k => heatWeight t (minmax s D q k)) 0)
end General

section General
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

omit [CompleteSpace H] in
theorem spectralJets_spec (D : Set (FormJet H ι)) q b
    (h : ∃ u, IsMinmaxEigenfamily D q b u) :
    IsMinmaxEigenfamily D q b (spectralJets D q b) := by
  classical
  simp only [spectralJets, dite_eq_left h]
  exact h.choose_spec

omit [CompleteSpace H] [Fintype ι] in
theorem compactResolution : CompactResolutionStatement (H := H) := by
  intro K _ R hcompact hsymm
  constructor
  · apply Submodule.orthogonal_eq_bot_iff.mp
    rw [Submodule.orthogonal_closure]
    exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hcompact hsymm
  · intro z hz
    exact ContinuousLinearMap.finite_dimensional_eigenspace hcompact z hz
end General

theorem containingCube : ContainingCubeStatement := by
  intro U hb
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  refine ⟨max C 0 + 1, by linarith [le_max_right C 0], ?_⟩
  intro x hx c
  have hcoord : |x c| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x c
  have hnorm := hC x hx
  change |x c| < max C 0 + 1
  linarith [le_max_left C 0]

theorem containerDomainMonotonicity : ContainerDomainMonotonicityStatement := by
  intro N U V a hUV
  apply closure_mono
  rintro u ⟨f, hf, hc, hs, hsym, hLp, hgrad, hu⟩
  refine ⟨f, hf, hc, ?_, hsym, hLp, hgrad, hu⟩
  intro X hX
  obtain ⟨hpos, hdist⟩ := hs hX
  exact ⟨fun j => hUV (hpos j), hdist⟩

theorem torusGeometry : TorusGeometryStatement := by
  intro N L a
  constructor
  · have heq : torusAllowed N L a =
        ⋂ i : Fin N, ⋂ j : Fin N,
          {X : Configuration N L | i ≠ j → a < torusDistance L (X i) (X j)} := by
      ext X
      simp [torusAllowed]
    rw [heq]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    by_cases hij : i ≠ j
    · have hc : Continuous (fun X : Configuration N L => torusDistance L (X i) (X j)) := by
        unfold torusDistance
        fun_prop
      simpa [hij] using isOpen_lt (show Continuous (fun _ : Configuration N L => a) from continuous_const) hc
    · simpa only [hij, false_implies, ofPred_true] using
        (isOpen_univ : IsOpen (Set.univ : Set (Configuration N L)))
  · intro σ X
    constructor
    · intro h i j hij
      exact h (σ i) (σ j) (fun he => hij (σ.injective he))
    · intro h i j hij
      have hh := h (σ.symm i) (σ.symm j) (fun he => hij (σ.symm.injective he))
      simpa [torusPermute] using hh

theorem containerGeometry : ContainerGeometryStatement := by
  intro N U a hopen
  constructor
  · have hpos : IsOpen {X : Ambient N | ∀ j, position X j ∈ U} := by
      have heq : {X : Ambient N | ∀ j, position X j ∈ U} =
          ⋂ j : Fin N, (fun X : Ambient N => position X j) ⁻¹' U := by ext X; simp
      rw [heq]
      apply isOpen_iInter_of_finite
      intro j
      apply hopen.preimage
      unfold position
      fun_prop
    have hdist : IsOpen {X : Ambient N | ∀ i j, i ≠ j → a < dist (position X i) (position X j)} := by
      have heq : {X : Ambient N | ∀ i j, i ≠ j → a < dist (position X i) (position X j)} =
          ⋂ i : Fin N, ⋂ j : Fin N,
            {X : Ambient N | i ≠ j → a < dist (position X i) (position X j)} := by ext X; simp
      rw [heq]
      apply isOpen_iInter_of_finite
      intro i
      apply isOpen_iInter_of_finite
      intro j
      by_cases hij : i ≠ j
      · have hc : Continuous (fun X : Ambient N => dist (position X i) (position X j)) := by
          unfold position
          fun_prop
        simpa [hij] using isOpen_lt (show Continuous (fun _ : Ambient N => a) from continuous_const) hc
      · simpa only [hij, false_implies, ofPred_true] using
          (isOpen_univ : IsOpen (Set.univ : Set (Ambient N)))
    exact hpos.inter hdist
  · intro σ X
    constructor
    · rintro ⟨hpos, hdist⟩
      refine ⟨?_, ?_⟩
      · intro j
        simpa [position, ambientPermute] using hpos (σ j)
      · intro i j hij
        simpa [position, ambientPermute] using hdist (σ i) (σ j) (fun he => hij (σ.injective he))
    · rintro ⟨hpos, hdist⟩
      refine ⟨?_, ?_⟩
      · intro j
        simpa [position, ambientPermute] using hpos (σ.symm j)
      · intro i j hij
        simpa [position, ambientPermute] using
          hdist (σ.symm i) (σ.symm j) (fun he => hij (σ.symm.injective he))

theorem torusFormDomain_closed (N : ℕ) (L : Length) (a : ℝ) :
    IsClosed (torusFormDomain N L a) := isClosed_closure

theorem containerFormDomain_closed (N : ℕ) (U : Set R3) (a : ℝ) :
    IsClosed (containerFormDomain N U a) := isClosed_closure

theorem rotating_zero {N : ℕ} (n center : R3) :
    (rotating n center 0 : ContainerJet N → ℝ) = kinetic := by
  funext u
  simp [rotating]

theorem rotatingPair_zero {N : ℕ} (n center : R3) :
    (rotatingPair n center 0 : ContainerJet N → ContainerJet N → ℂ) = kineticPair := by
  funext v u
  simp [rotatingPair]

theorem twisted_zero {N : ℕ} {L : Length} :
    (twisted 0 : TorusJet N L → ℝ) = kinetic := by
  funext u
  simp [twisted, kinetic, norm_smul]

theorem twistedPair_zero {N : ℕ} {L : Length} :
    (twistedPair 0 : TorusJet N L → TorusJet N L → ℂ) = kineticPair := by
  funext v u
  simp [twistedPair, kineticPair, inner_smul_left, inner_smul_right, ← mul_assoc]

end SFLean.Full.Operators
