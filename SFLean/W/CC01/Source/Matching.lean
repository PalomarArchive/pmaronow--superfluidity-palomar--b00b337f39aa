module

public import SFLean.W.CC01.Source.Product
public import SFLean.W.LNX045.Slice
public import SFLean.W.LNX038.Invariance
public import SFLean.W.LNX038.BridgeProduct
public import SFLean.W.LNX039.Matching
public import SFLean.W.LNX042.Matching

@[expose] public section

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.CC01.Source
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem measurableSet_pairCheck (p : Parameters) (E : Exposed p) :
    MeasurableSet {z : Row p → Path | pairCheck p E z} := by
  have h := (SFLean.Full.W.LNX042.pairCheck_borel p).preimage
    (measurable_prodMk_left (x := E))
  exact h

def erasedKey (p : Parameters) (E : Exposed p) (π : Equiv.Perm (Row p))
    (i : Row p) (z : Row p → Path) : SourceKey p :=
  (E, (⟨π, π.bijective⟩, Function.update z i (ContinuousMap.const Time 0)))

theorem measurable_erasedKey (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (i : Row p) : Measurable (erasedKey p E π i) :=
  measurable_const.prodMk (measurable_const.prodMk measurable_update_left)

theorem erasedKey_update (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (i : Row p) (z : Row p → Path) (w : Path) :
    erasedKey p E π i (Function.update z i w) = erasedKey p E π i z := by
  simp only [erasedKey, Function.update_idem]

theorem sourceKey_reconstruct_of_expose (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (i : Row p) (z : Row p → Path)
    (hE : expose p (reconstruct p E π z) = E) :
    sourceKey p i (reconstruct p E π z) = erasedKey p E π i z := by
  apply Prod.ext hE
  change ((⟨π, π.bijective⟩ : SFLean.Full.Defs.Paths.PermCode p.N),
      fun k : Row p => if k = i then ContinuousMap.const Time 0 else z k) =
    ((⟨π, π.bijective⟩ : SFLean.Full.Defs.Paths.PermCode p.N),
      Function.update z i (ContinuousMap.const Time 0))
  apply Prod.ext
  · rfl
  · funext k
    by_cases hk : k = i
    · subst k
      simp only [ite_true, Function.update_self]
    · simp only [if_neg hk, Function.update_of_ne hk]

theorem ae_referenceRow_support (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) :
    ∀ᵐ z ∂Measure.pi (referenceRow p E π),
      (∀ k ∈ rows p E, z k ∈ permitted p E k (π k)) ∧
      (∀ k ∉ rows p E, z k = frozenPath p E k) := by
  letI := SFLean.Full.W.LNX038.referenceRow_finite p E π
  have h (k : Row p) : ∀ᵐ w ∂referenceRow p E π k,
      (k ∈ rows p E → w ∈ permitted p E k (π k)) ∧
      (k ∉ rows p E → w = frozenPath p E k) := by
    by_cases hk : k ∈ rows p E
    · simp only [referenceRow, if_pos hk]
      filter_upwards [ae_restrict_mem ((SFLean.Full.W.LNX045.measurableSet_permitted
        p k (π k)).preimage (measurable_const.prodMk measurable_id))] with w hw
      exact ⟨fun _ => hw, fun hn => (hn hk).elim⟩
    · simp only [referenceRow, if_neg hk]
      filter_upwards [show ∀ᵐ w ∂Measure.dirac (frozenPath p E k),
          w = frozenPath p E k from
        (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).mpr rfl]
        with w hw
      exact ⟨fun hn => (hk hn).elim, fun _ => hw⟩
  have hall : ∀ᵐ z ∂Measure.pi (referenceRow p E π), ∀ k,
      (k ∈ rows p E → z k ∈ permitted p E k (π k)) ∧
      (k ∉ rows p E → z k = frozenPath p E k) :=
    ae_all_iff.mpr fun k => Measure.tendsto_eval_ae_ae.eventually (h k)
  filter_upwards [hall] with z hz
  exact ⟨fun k hk => (hz k).1 hk, fun k hk => (hz k).2 hk⟩

theorem ae_sourceKey_reconstruct (p : Parameters) (E : Exposed p) (hE : attained p E)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p E π) (i : Row p) :
    ∀ᵐ z ∂(Measure.pi (referenceRow p E π)).restrict {z | pairCheck p E z},
      sourceKey p i (reconstruct p E π z) = erasedKey p E π i z := by
  obtain ⟨a, ha, rfl⟩ := hE
  filter_upwards [(ae_referenceRow_support p (expose p a) π).filter_mono
    (ae_restrict_le (s := {z | pairCheck p (expose p a) z}))] with z hz
  exact sourceKey_reconstruct_of_expose p _ π i z
    (SFLean.Full.W.LNX038.expose_reconstruct p a ha π hπ z hz.1 hz.2)

theorem ae_sourceRowKernel_slice (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (i : Row p) (hi : i ∈ rows p E) :
    ∀ᵐ z ∂(Measure.pi (referenceRow p E π)).restrict {z | pairCheck p E z},
      sourceRowKernel p i (erasedKey p E π i z) = normalize
        ((referenceRow p E π i).restrict {w | pairCheck p E (Function.update z i w)}) := by
  letI := SFLean.Full.W.LNX038.referenceRow_finite p E π
  have hA := measurableSet_pairCheck p E
  filter_upwards [ae_restrict_mem hA,
    ae_coordinate_slice_ne_zero (referenceRow p E π) _ hA i] with z hz hpos
  have hs := SFLean.Full.W.LNX045.sourceRowRaw_eq_coordinate_slice p E π i hi z
    (fun a ha b hb hab _ _ => hz a ha b hb hab)
  have he : ((referenceRow p E π i).restrict
      {w | pairCheck p E (Function.update z i w)}) =
      sourceRowRaw p i (erasedKey p E π i z) := by
    rw [erasedKey, SFLean.Full.W.LNX045.sourceRowRaw_update_self]
    exact hs
  rw [SFLean.Full.W.LNX045.sourceRowKernel_eq_law, sourceRowLaw, ← he,
    if_pos ⟨hpos, measure_ne_top _ _⟩]

theorem lintegral_matchingMeasure_source (p : Parameters) (E : Exposed p)
    (hE : attained p E) (π : Equiv.Perm (Row p)) (i : Row p) (hi : i ∈ rows p E)
    (f : SourceKey p × Path → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (sourceKey p i z, pathOf p z.1 i) ∂matchingMeasure p E π) =
      ∫⁻ z, ∫⁻ w, f (sourceKey p i z, w) ∂sourceRowKernel p i (sourceKey p i z)
        ∂matchingMeasure p E π := by
  letI := SFLean.Full.W.LNX038.referenceRow_finite p E π
  letI := SFLean.Full.W.LNX045.sourceRowKernel_markov p i
  have hg : Measurable (fun z : Marked p => ∫⁻ w,
      f (sourceKey p i z, w) ∂sourceRowKernel p i (sourceKey p i z)) :=
    hf.lintegral_kernel_prod_right'.comp (SFLean.Full.W.LNX045.measurable_sourceKey p i)
  have hf' : Measurable (fun z : Marked p => f (sourceKey p i z, pathOf p z.1 i)) :=
    hf.comp ((SFLean.Full.W.LNX045.measurable_sourceKey p i).prodMk
      ((SFLean.Full.W.LNX045.measurable_pathOf p i).comp measurable_fst))
  have hrec : Measurable (reconstruct p E π) :=
    (SFLean.Full.W.LNX038.measurable_reconstruct p π).comp
      (measurable_const.prodMk measurable_id)
  unfold matchingMeasure
  split_ifs with hπ
  · rw [lintegral_map hf' hrec, lintegral_map hg hrec]
    calc
      _ = ∫⁻ z, f (erasedKey p E π i z, z i)
          ∂(Measure.pi (referenceRow p E π)).restrict {z | pairCheck p E z} := by
        apply lintegral_congr_ae
        filter_upwards [ae_sourceKey_reconstruct p E hE π hπ i] with z hz
        rw [hz, SFLean.Full.W.LNX045.pathOf_reconstruct]
      _ = ∫⁻ z, ∫⁻ w, f (erasedKey p E π i z, w)
          ∂sourceRowKernel p i (erasedKey p E π i z)
          ∂(Measure.pi (referenceRow p E π)).restrict {z | pairCheck p E z} :=
        lintegral_coordinate_kernel (referenceRow p E π) _
          (measurableSet_pairCheck p E) i
          (erasedKey p E π i) (measurable_erasedKey p E π i)
          (erasedKey_update p E π i) (sourceRowKernel p i)
          (ae_sourceRowKernel_slice p E π i hi) f hf
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [ae_sourceKey_reconstruct p E hE π hπ i] with z hz
        rw [hz]
  · simp only [lintegral_zero_measure]

theorem lintegral_matchingRaw_source (p : Parameters) (E : Exposed p)
    (hE : attained p E) (i : Row p) (hi : i ∈ rows p E)
    (f : SourceKey p × Path → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (sourceKey p i z, pathOf p z.1 i) ∂matchingRaw p E) =
      ∫⁻ z, ∫⁻ w, f (sourceKey p i z, w) ∂sourceRowKernel p i (sourceKey p i z)
        ∂matchingRaw p E := by
  simp only [matchingRaw, lintegral_sum_measure]
  exact tsum_congr fun π => lintegral_matchingMeasure_source p E hE π i hi f hf

end SFLean.Full.W.CC01.Source
