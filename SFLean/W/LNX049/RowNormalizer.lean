module

public import SFLean.Full.NCRI.LocalNodes
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LNX049

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem bridgeMeasure_finite (δ : Duration) (y z : R3) :
    IsFiniteMeasure (bridgeMeasure δ y z) := by
  let : IsProbabilityMeasure SFLean.Full.Defs.Paths.noiseLaw := by
    unfold SFLean.Full.Defs.Paths.noiseLaw
    infer_instance
  let : IsProbabilityMeasure (SFLean.Full.Defs.Paths.independentNoise 1) := by
    unfold SFLean.Full.Defs.Paths.independentNoise
    infer_instance
  let : IsFiniteMeasure (bridgeLaw δ y z) := by
    unfold bridgeLaw SFLean.Full.Defs.Paths.singleBridge
      SFLean.Full.Defs.Paths.normalizedEuclideanBridge
    infer_instance
  exact (bridgeLaw δ y z).smul_finite ENNReal.ofReal_ne_top

theorem sourceRowRaw_le_bridge (p : Parameters) (i : Row p) (e : SourceKey p) :
    sourceRowRaw p i e ≤ bridgeMeasure (delta p) (e.1.1.1 i) (e.1.1.2 (e.2.1.val i)) := by
  exact Measure.restrict_le_self.trans Measure.restrict_le_self

theorem acceptance_product (p : Parameters) (E : Exposed p) (i : Row p)
    (z : Row p → Path) (w : Path) :
    (∏ k ∈ rows p E \ {i}, {w' | pass p E i k w' (z k)}.indicator (1 : Path → ℝ≥0∞) w) =
      {w' | ∀ k ∈ rows p E, k ≠ i → pass p E i k w' (z k)}.indicator 1 w := by
  rw [prod_indicator_const_apply]
  simp only [one_pow]
  congr 1
  ext w'
  simp

theorem RowNormalizerStatement_holds : SFLean.Full.NCRI.Local.RowNormalizerStatement := by
  intro p _hp Ct _hCt hIns herr E hv hs π _hf hb i hi hm z hz
  dsimp only
  let e : SourceKey p := (E,(⟨π,π.bijective⟩,z))
  have hdom := sourceRowRaw_le_bridge p i e
  let _ := bridgeMeasure_finite (delta p) (E.1.1 i) (E.1.2 (π i))
  have hfin : sourceRowRaw p i e univ ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ _) (Measure.le_iff'.1 hdom univ)
  refine ⟨hdom, hfin, ?_⟩
  have hallowed : ∀ k ∈ rows p E \ {i}, z k ∈ permitted p E k (π k) := by
    intro k hk
    obtain ⟨hk, hki⟩ := Finset.mem_sdiff.mp hk
    exact hz k hk (by simpa using hki)
  have hin := hIns E hv hs π hb i hi hm (rows p E \ {i}) (by rfl) z hallowed
  have haccept :
      (∫⁻ w, ∏ k ∈ rows p E \ {i}, {w' | pass p E i k w' (z k)}.indicator 1 w
        ∂rowKernel p E i (π i)) ≤ sourceRowRaw p i e univ := by
    simp_rw [acceptance_product]
    change (∫⁻ w, {w' | ∀ k ∈ rows p E, k ≠ i → pass p E i k w' (z k)}.indicator 1 w
      ∂rowKernel p E i (π i)) ≤
      ((rowKernel p E i (π i)).restrict
        {w | ∀ k ∈ rows p E, k ≠ i → pass p E i k w (z k)}) univ
    rw [Measure.restrict_apply_univ]
    exact lintegral_indicator_one_le _
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).mp
  calc
    ENNReal.ofReal (lowerRowMass p.t.val / 2) =
        ENNReal.ofReal (1/2 : ℝ) * ENNReal.ofReal (lowerRowMass p.t.val) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (1-247^3*p.groups*p.perCell*Ct*D p ^ (-(1/4) : ℝ)) *
        rowKernel p E i (π i) univ := by
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) hm
    _ ≤ sourceRowRaw p i e univ := hin.trans haccept

end SFLean.Full.W.LNX049
