module

public import SFLean.W.CFD23.Domains
public import SFLean.W.DEDUP12.BaseCases
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD23
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.CFD23
open SFLean.Full.W.THW007

theorem projected_spectrum (g : Geometry) (hg : geometryValid g)
    (r : ℝ) (n : ℕ) (b : Bool) (hne : nonzeroSector g r (n+1))
    (W : Point → ℝ) (hW : boundedField W) :
    ∃ (a : ℕ → ℝ) (v : ℕ → Jet g (n+1)), projectedSpectrum g r n b W a v := by
  let D : Set (HilbertJet g (n+1)) := projectedHilbert g r n b
  let q := fun u => fieldEnergy W (jetEquiv g (n+1) u)
  let f := fun u v => formPair W (jetEquiv g (n+1) u) (jetEquiv g (n+1) v)
  have hq := projectedHilbert_closed_field (g := g) (r := r) (n := n) (b := b) hW
  have hf := SFLean.Full.W.DEDUP12.fieldPairLaws (projectedForm g r n b) hW
  obtain ⟨c, _, R, hR, hRc, hRs, hRi, hRp⟩ :=
    SFLean.Full.Fix2.OP.positiveShiftedResolventV2 D q f hq hf
      (projectedHilbert_compact g hg r n b)
  obtain ⟨s, e, he⟩ := SFLean.Full.Fix2.OP.compactBasisEnumerationV2
    SFLean.Full.Operators.compactResolution D R
      (projectedHilbert_infinite g hg r n b hne) hRc hRs hRi hRp
  obtain ⟨u, hu⟩ :=
    SFLean.Full.Operators.Fix.Reuse.OPW063.ResolventToFormEigenfamilyStatement_holds
      D q f c R s e hq hf hR he
  have hs : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨he.2.2.2.2.1, Eventually.of_forall he.2.2.1⟩
  have hi : Tendsto (fun k => (s k)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hs
  refine ⟨fun k => (s k)⁻¹ - c, fun k => jetEquiv g (n+1) (u k),
    hu.2.2.2.1, ?_, hu.2.1, ?_, ?_⟩
  · simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c) hi
  · have hc := congrArg (fun E : Submodule ℂ (Scalar g (n+1)) =>
      (E : Set (Scalar g (n+1)))) hu.2.2.1
    exact hc.trans (congrArg (fun E : Submodule ℂ (Scalar g (n+1)) =>
      (E : Set (Scalar g (n+1)))) (projectedHilbert_carrier g r n b))
  · intro k
    refine ⟨hu.1 k, ?_⟩
    intro v hv
    let z := SFLean.Full.W.ARM11.liftTo (projectedForm g r n b) v hv
    have hh := hu.2.2.2.2 k z z.property
    change formPair W (jetEquiv g (n+1) z) _ = _ at hh
    simpa only [z, SFLean.Full.W.ARM11.jetEquiv_liftTo,
      SFLean.Full.W.ARM11.scalar_liftTo, SFLean.Full.W.THX001.scalar_jetEquiv] using hh

theorem projected_minmax {g : Geometry} {r : ℝ} {n : ℕ} {b : Bool}
    {W : Point → ℝ} (hW : boundedField W) {a : ℕ → ℝ} {v : ℕ → Jet g (n+1)}
    (hs : projectedSpectrum g r n b W a v) (k : ℕ) :
    minmaxOn (projectedForm g r n b : Set (Jet g (n+1))) (fieldEnergy W) k =
      (a k : EReal) := by
  apply SFLean.Full.W.DEDUP12.field_ordered_weak_minmax (projectedForm g r n b)
    ?_ hW hs.2.2.1 ?_ hs.1 hs.2.2.2.2 k
  · intro u hu v hv he
    exact SFLean.Full.W.THX001.form_scalar_injOn g r (n+1) univ false
      (projectedForm_subset_labelled g r n b hu)
      (projectedForm_subset_labelled g r n b hv) he
  · intro u hu
    rw [hs.2.2.2.1]
    exact Submodule.le_topologicalClosure _ ⟨u, hu, rfl⟩

theorem projectedPartition_eq_heat {p : Parameters} {n : ℕ} {b : Bool}
    (_hT : 0 < p.T) {W : Point → ℝ} (hW : boundedField W) {a : ℕ → ℝ}
    {v : ℕ → Jet p.geometry (n+1)}
    (hs : projectedSpectrum p.geometry (radius p) n b W a v) :
    projectedPartition p n b W = ∑' k, ENNReal.ofReal (Real.exp (-a k/p.T)) := by
  have h : projectedPartition p n b W = ∑' k,
      heatWeight p.T (minmaxOn
        (projectedForm p.geometry (radius p) n b : Set (Jet p.geometry (n+1)))
        (fieldEnergy W) k) := by
    cases b <;> simp only [projectedPartition, partition, distinguishedPartition,
      Nat.succ_ne_zero, ↓reduceIte, spectralLevel] <;> rfl
  rw [h]
  apply tsum_congr
  intro k
  rw [projected_minmax hW hs k]
  simp only [heatWeight, EReal.coe_ne_top, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe]

theorem projectedPartition_zero_of_no_sector (p : Parameters)
    (hg : geometryValid p.geometry) (n : ℕ) (b : Bool) (W : Point → ℝ)
    (hne : ¬ nonzeroSector p.geometry (radius p) (n+1)) :
    projectedPartition p n b W = 0 := by
  have hm (k : ℕ) : minmaxOn
      (projectedForm p.geometry (radius p) n b : Set (Jet p.geometry (n+1)))
      (fieldEnergy W) k = ⊤ := by
    apply SFLean.Full.W.DEDUP12.minmaxOn_eq_top_of_zero_domain
    intro u hu
    exact labelled_zero_of_no_sector _ hg _ _ hne u
      (projectedForm_subset_labelled _ _ _ _ hu)
  have h : projectedPartition p n b W = ∑' k,
      heatWeight p.T (minmaxOn
        (projectedForm p.geometry (radius p) n b : Set (Jet p.geometry (n+1)))
        (fieldEnergy W) k) := by
    cases b <;> simp only [projectedPartition, partition, distinguishedPartition,
      Nat.succ_ne_zero, ↓reduceIte, spectralLevel] <;> rfl
  rw [h]
  simp only [hm, heatWeight, ↓reduceIte, tsum_zero]

end SFLean.Full.W.CFD23
