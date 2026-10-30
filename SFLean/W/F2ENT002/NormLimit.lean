module

public import SFLean.W.F2ENT002.Identification

@[expose] public section

namespace SFLean.Full.W.F2ENT002
noncomputable section
open SFLean.Full.Entropy
open scoped BigOperators Topology ComplexOrder Classical
open Filter ContinuousLinearMap InnerProductSpace

variable {A B C : Type*} [Encodable A] [Encodable B] [Encodable C]

theorem compatible_middle (s : Triple A B C) (hc : Compatible s) (hd : TripleDensity s) :
    Marginal (splitMiddle A B C) s.full s.middle := by
  intro i j
  have hs := (sliceOperator_summable_norm (splitMiddle A B C) hd.1.1 hd.1.2.summable).of_norm
  have hh := ((apply ℂ (Hilbert B) (coordinateBasis B j)).hasSum hs.hasSum).mapL
    (innerSL ℂ (coordinateBasis B i))
  have hf : Summable (fun ac : A × C => inner ℂ (coordinateBasis _ ((ac.1,i),ac.2))
      (s.full (coordinateBasis _ ((ac.1,j),ac.2)))) := by
    simpa [apply_apply, innerSL_apply_apply, sliceOperator_coeff, splitMiddle] using hh.summable
  rw [hc.2.2 i j]
  change (∑' a, inner ℂ (coordinateBasis _ (a,i)) (s.left (coordinateBasis _ (a,j)))) =
    ∑' ac : A × C, inner ℂ (coordinateBasis _ ((ac.1,i),ac.2))
      (s.full (coordinateBasis _ ((ac.1,j),ac.2)))
  calc
    _ = ∑' a : A, ∑' c : C, inner ℂ (coordinateBasis _ ((a,i),c))
        (s.full (coordinateBasis _ ((a,j),c))) := by
      apply tsum_congr
      intro a
      exact hc.1 (a,i) (a,j)
    _ = _ := hf.tsum_prod.symm

theorem LocalEmbeddedNormLimitStatementV2_holds (A B C : Type*)
    [Encodable A] [Encodable B] [Encodable C] :
    SFLean.Full.Fix2.ENT.LocalEmbeddedNormLimitStatementV2 A B C := by
  intro s hc hd k
  have hA := encodedSet_tendsto A
  have hB := encodedSet_tendsto B
  have hC := encodedSet_tendsto C
  have hAB := product_tendsto _ _ hA hB
  have hBC := product_tendsto _ _ hB hC
  have hAC := product_tendsto _ _ hA hC
  have hABC := product_tendsto _ _ hAB hC
  fin_cases k
  · change Tendsto (fun n => ‖(Fix.localEmbeddedV2 s n).full - s.full‖) atTop (𝓝 0)
    simp_rw [embedded_full_eq]
    exact tendsto_iff_norm_sub_tendsto_zero.mp
      (projection_truncate_limit hd.1.1 hd.1.2.summable _ hABC)
  · change Tendsto (fun n => ‖(Fix.localEmbeddedV2 s n).middle - s.middle‖) atTop (𝓝 0)
    simp_rw [embedded_middle_eq]
    exact tendsto_iff_norm_sub_tendsto_zero.mp
      (marginal_cutoff_limit (splitMiddle A B C) hd.1.1 hd.1.2.summable hd.2.1
        (compatible_middle s hc hd) _ _ hB hAC)
  · change Tendsto (fun n => ‖(Fix.localEmbeddedV2 s n).left - s.left‖) atTop (𝓝 0)
    simp_rw [embedded_left_eq]
    exact tendsto_iff_norm_sub_tendsto_zero.mp
      (marginal_cutoff_limit (Equiv.refl ((A × B) × C)) hd.1.1 hd.1.2.summable hd.2.2.1
        hc.1 _ _ hAB hC)
  · change Tendsto (fun n => ‖(Fix.localEmbeddedV2 s n).right - s.right‖) atTop (𝓝 0)
    simp_rw [embedded_right_eq]
    exact tendsto_iff_norm_sub_tendsto_zero.mp
      (marginal_cutoff_limit (splitBC A B C) hd.1.1 hd.1.2.summable hd.2.2.2
        hc.2.1 _ _ hBC hA)

end
end SFLean.Full.W.F2ENT002
