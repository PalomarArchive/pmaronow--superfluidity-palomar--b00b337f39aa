module

public import SFLean.W.RESID220.Infinite

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID220
open SFLean.Full.Thermal.Energy SFLean.Full.W.THW007

theorem labelled_weak_basis (g : Geometry) (hg : geometryValid g)
    (r : ℝ) (j : ℕ) (hj : 0 < j)
    (hn : ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1)
    (W : Point → ℝ) (hW : boundedField W) :
    ∃ (a : ℕ → ℝ) (v : ℕ → Jet g j),
      Monotone a ∧ Tendsto a atTop atTop ∧
      Orthonormal ℂ (fun k => (v k).1) ∧
      closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j)) =
        scalarCarrier g r j false ∧
      ∀ k, v k ∈ formDomain g r j univ false ∧
        ∀ u ∈ formDomain g r j univ false,
          formPair W u (v k) = (a k : ℂ) * inner ℂ u.1 (v k).1 := by
  let D : Set (HilbertJet g j) := labelledHilbertForm g r j
  let q := fun u => fieldEnergy W (jetEquiv g j u)
  let b := fun v u => formPair W (jetEquiv g j v) (jetEquiv g j u)
  have hq := labelled_closed_field (g := g) (j := j) (r := r) hW
  have hb := SFLean.Full.W.DEDUP12.fieldPairLaws (labelledForm g r j) hW
  obtain ⟨c, _, R, hR, hRc, hRs, hRi, hRp⟩ :=
    SFLean.Full.Fix2.OP.positiveShiftedResolventV2 D q b hq hb
      (labelled_compact g hg r j)
  obtain ⟨s, e, he⟩ := SFLean.Full.Fix2.OP.compactBasisEnumerationV2
    SFLean.Full.Operators.compactResolution D R (labelled_infinite g hg r j hj hn)
      hRc hRs hRi hRp
  obtain ⟨u, hu⟩ :=
    SFLean.Full.Operators.Fix.Reuse.OPW063.ResolventToFormEigenfamilyStatement_holds
      D q b c R s e hq hb hR he
  have hs : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨he.2.2.2.2.1, Eventually.of_forall he.2.2.1⟩
  have hi : Tendsto (fun k => (s k)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hs
  refine ⟨fun k => (s k)⁻¹ - c, fun k => jetEquiv g j (u k),
    hu.2.2.2.1, ?_, hu.2.1, ?_, ?_⟩
  · simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c) hi
  · have hc := congrArg (fun E : Submodule ℂ (Scalar g j) =>
      (E : Set (Scalar g j))) hu.2.2.1
    exact hc.trans (labelled_physical_carrier g r j)
  · intro k
    refine ⟨hu.1 k, ?_⟩
    intro v hv
    have hh := hu.2.2.2.2 k (labelledLift v hv) (labelledLift v hv).property
    change formPair W (jetEquiv g j (labelledLift v hv)) _ = _ at hh
    simpa only [jetEquiv_labelledLift, scalar_labelledLift,
      SFLean.Full.W.THX001.scalar_jetEquiv] using hh

theorem labelled_minmax {g : Geometry} {r : ℝ} {j : ℕ}
    {W : Point → ℝ} (hW : boundedField W) {a : ℕ → ℝ} {v : ℕ → Jet g j}
    (hon : Orthonormal ℂ (fun i => (v i).1))
    (hc : closure (Submodule.span ℂ (range (fun i => (v i).1)) : Set (Scalar g j)) =
      scalarCarrier g r j false)
    (ha : Monotone a)
    (he : ∀ i, v i ∈ formDomain g r j univ false ∧
      ∀ u ∈ formDomain g r j univ false,
        formPair W u (v i) = (a i : ℂ) * inner ℂ u.1 (v i).1)
    (k : ℕ) : minmaxOn (formDomain g r j univ false) (fieldEnergy W) k = (a k : EReal) := by
  apply SFLean.Full.W.DEDUP12.field_ordered_weak_minmax (labelledForm g r j)
    (SFLean.Full.W.THX001.form_scalar_injOn g r j univ false) hW hon ?_ ha he k
  intro u hu
  rw [hc]
  exact subset_closure ⟨u, hu, rfl⟩

theorem labelled_basis_resolution (g : Geometry) (hg : geometryValid g)
    (r : ℝ) (j : ℕ) (hj : 0 < j)
    (hn : ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1)
    (W : Point → ℝ) (hW : boundedField W) :
    ∃ (a : ℕ → ℝ) (v : ℕ → Jet g j),
      Monotone a ∧ Tendsto a atTop atTop ∧
      Orthonormal ℂ (fun k => (v k).1) ∧
      closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j)) =
        scalarCarrier g r j false ∧
      (∀ k, minmaxOn (formDomain g r j univ false) (fieldEnergy W) k = (a k : EReal)) ∧
      ∀ k, v k ∈ formDomain g r j univ false ∧
        ∀ u ∈ formDomain g r j univ false,
          formPair W u (v k) = (a k : ℂ) * inner ℂ u.1 (v k).1 := by
  obtain ⟨a, v, ha, ht, hon, hc, he⟩ := labelled_weak_basis g hg r j hj hn W hW
  exact ⟨a, v, ha, ht, hon, hc, labelled_minmax hW hon hc ha he, he⟩

end SFLean.Full.W.RESID220
