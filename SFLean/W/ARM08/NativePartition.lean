module

public import SFLean.Full.Contrib.ARM.Dict
public import SFLean.W.F2SAN006.Kernels
public import SFLean.W.THW018.TorusBasic

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.ARM08
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.ARM

theorem toStart_measurable (j : ℕ) :
    Measurable (toStart : Config j → SFLean.Full.Defs.Paths.Start j) := by
  unfold toStart
  fun_prop

theorem zeroKernel_nonneg (L : SFLean.Full.Defs.Paths.Length) (r : ℝ) (j : ℕ)
    (u : ℝ) (X Y : Config j) :
    0 ≤ (zeroKernel L).labelled r j (fun _ => 0) u X Y :=
  ENNReal.toReal_nonneg

theorem half_product_integrable (hb : NativeKernelBoundsStatement)
    (L : SFLean.Full.Defs.Paths.Length) (r : ℝ) (j : ℕ) (t : ℝ)
    (hr : 0 < r) (ht : 0 < t) (X Y : Config j) :
    Integrable (fun Z =>
      (zeroKernel L).labelled r j (fun _ => 0) (t/2) X Z *
      (zeroKernel L).labelled r j (fun _ => 0) (t/2) Z Y)
      (configLaw (.torus L) j) := by
  let := SFLean.Full.W.THW018.torusConfig_finite L j
  obtain ⟨_, hm, B, hB, hbound⟩ := hb L r j (t/2) hr (half_pos ht)
  apply (integrable_const (B * B)).mono_nonneg
    (hm.of_uncurry_left.mul hm.of_uncurry_right).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun Z =>
      mul_nonneg (zeroKernel_nonneg L r j (t/2) X Z)
        (zeroKernel_nonneg L r j (t/2) Z Y)
  · exact Filter.Eventually.of_forall fun Z =>
      mul_le_mul (hbound X Z) (hbound Z Y)
        (zeroKernel_nonneg L r j (t/2) Z Y) hB

theorem labelled_eq_ofReal_split (hb : NativeKernelBoundsStatement)
    (hs : StartLawStatement) (L : SFLean.Full.Defs.Paths.Length)
    (r : ℝ) (j : ℕ) (t : ℝ) (hr : 0 < r) (ht : 0 < t) (X Y : Config j) :
    SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r t
        (toStart X) (toStart Y) =
      ENNReal.ofReal (splitKernel (.torus L) (zeroKernel L) r j (fun _ => 0) t X Y) := by
  have hh : 0 < t/2 := half_pos ht
  have hf := (hb L r j (t/2) hr hh).1
  have hm := SFLean.Full.W.F2SAN006.measurable_labelledKernel
    (.torus L) j r (t/2) isOpen_univ
  have hprod : Measurable (fun Z : SFLean.Full.Defs.Paths.Start j =>
      SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r (t/2) (toStart X) Z *
      SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r (t/2) Z (toStart Y)) :=
    hm.of_uncurry_left.mul hm.of_uncurry_right
  have hsplit := SFLean.Full.W.F2SAN006.labelled_split
    (.torus L) j r (t/2) (t/2) isOpen_univ hh hh (toStart X) (toStart Y)
  symm
  unfold splitKernel
  rw [ofReal_integral_eq_lintegral_ofReal (half_product_integrable hb L r j t hr ht X Y)
    (Filter.Eventually.of_forall fun Z =>
      mul_nonneg (zeroKernel_nonneg L r j (t/2) X Z)
        (zeroKernel_nonneg L r j (t/2) Z Y))]
  calc
    _ = ∫⁻ Z : Config j,
        SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r (t/2) (toStart X) (toStart Z) *
        SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r (t/2) (toStart Z) (toStart Y)
        ∂configLaw (.torus L) j := by
      apply lintegral_congr
      intro Z
      dsimp only [zeroKernel]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hf X Z), ENNReal.ofReal_toReal (hf Z Y)]
    _ = ∫⁻ Z : SFLean.Full.Defs.Paths.Start j,
        SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r (t/2) (toStart X) Z *
        SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r (t/2) Z (toStart Y)
        ∂SFLean.Full.Defs.Paths.startLaw j L := by
      rw [← hs L j, lintegral_map hprod (toStart_measurable j)]
    _ = _ := by
      simpa only [add_halves, SFLean.Full.Thermal.Slab.positionLaw] using hsplit

theorem NativePartitionSplitStatement_holds :
    SFLean.Full.Contrib.ARM.NativePartitionSplitStatement := by
  intro hb hs q hq j
  have hr : 0 < radius (energyParameters q) := div_pos hq.2.2.1 hq.2.2.2.2
  have ht : 0 < q.T.val⁻¹ := inv_pos.mpr q.T.property
  have hm := SFLean.Full.W.F2SAN006.measurable_labelledKernel
    (.torus (SFLean.Full.Contrib.SUPT.length q)) j (radius (energyParameters q))
      q.T.val⁻¹ isOpen_univ
  have hsym := SFLean.Full.W.F2SAN006.measurable_symmetricKernel
    (.torus (SFLean.Full.Contrib.SUPT.length q)) j (radius (energyParameters q))
      q.T.val⁻¹ isOpen_univ
  have hdiag : Measurable (fun X : SFLean.Full.Defs.Paths.Start j =>
      SFLean.Full.Thermal.Slab.symmetricKernel
        (.torus (SFLean.Full.Contrib.SUPT.length q)) j (radius (energyParameters q))
        q.T.val⁻¹ X X) := hsym.comp
          (f := fun X : SFLean.Full.Defs.Paths.Start j => (X, X))
          (measurable_id.prodMk measurable_id)
  have hp (π : Equiv.Perm (Fin j)) : Measurable (fun X : Config j =>
      SFLean.Full.Thermal.Slab.labelledKernel
        (.torus (SFLean.Full.Contrib.SUPT.length q)) j (radius (energyParameters q))
        q.T.val⁻¹ (toStart X) (fun i => toStart X (π i))) := by
    exact hm.comp (f := fun X : Config j => (toStart X, fun i => toStart X (π i)))
      ((toStart_measurable j).prodMk (by
        apply Measurable.of_eval
        intro i
        exact (measurable_pi_apply (π i)).comp (toStart_measurable j)))
  unfold SFLean.Full.Thermal.Slab.partitionAt
  change (∫⁻ X, SFLean.Full.Thermal.Slab.symmetricKernel
    (.torus (SFLean.Full.Contrib.SUPT.length q)) j (radius (energyParameters q))
    q.T.val⁻¹ X X ∂SFLean.Full.Defs.Paths.startLaw j
      (SFLean.Full.Contrib.SUPT.length q)) = _
  rw [← hs (SFLean.Full.Contrib.SUPT.length q) j,
    lintegral_map hdiag (toStart_measurable j)]
  simp only [SFLean.Full.Thermal.Slab.symmetricKernel]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun π _ => hp π),
    lintegral_finsetSum _ (fun π _ => hp π)]
  unfold fullTrace
  congr 1
  · simp [ENNReal.ofReal_inv_of_pos
      (show (0 : ℝ) < (Nat.factorial j : ℝ) by positivity)]
  · apply Finset.sum_congr rfl
    intro π _
    apply lintegral_congr
    intro X
    exact labelled_eq_ofReal_split hb hs _ _ j _ hr ht X (fun i => X (π i))

end SFLean.Full.W.ARM08
