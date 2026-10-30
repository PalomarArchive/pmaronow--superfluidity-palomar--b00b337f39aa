module

public import SFLean.W.F2LTO006.Geometry
public import SFLean.W.F2LTO006.Periodicity

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.W.F2LTO006
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem overlap_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (hμ : μ univ = 1) (s t : Set α) (ht : MeasurableSet t)
    (hs' : ENNReal.ofReal (0.99 : ℝ) ≤ μ s)
    (ht' : ENNReal.ofReal (0.99 : ℝ) ≤ μ t) :
    ENNReal.ofReal (0.98 : ℝ) ≤ μ (s ∩ t) := by
  apply (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
  calc
    1 + ENNReal.ofReal (0.98 : ℝ) =
        ENNReal.ofReal (0.99 : ℝ) + ENNReal.ofReal (0.99 : ℝ) := by
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (1 : ℝ) from ENNReal.ofReal_one.symm,
        ← ENNReal.ofReal_add (by norm_num), ← ENNReal.ofReal_add (by norm_num)] <;> norm_num
    _ ≤ μ s + μ t := add_le_add hs' ht'
    _ = μ (s ∪ t) + μ (s ∩ t) := (measure_union_add_inter s ht).symm
    _ ≤ 1 + μ (s ∩ t) := add_le_add ((measure_mono (subset_univ _)).trans_eq hμ) le_rfl

theorem plus_box_measure (p : SlabParams) (E : Exposed p) (l : Row p)
    (v w : Cell p) (hplus : Measurable (pPlusV2 p E l)) :
    (euclideanLebesgue.restrict (targetBoxV2 p v w))
        {u | ENNReal.ofReal (0.9 : ℝ) ≤ pPlusV2 p E l u} =
      (euclideanLebesgue.restrict (cellBox p w))
        {u | ENNReal.ofReal (0.9 : ℝ) ≤ pPlusV2 p E l u} := by
  let d := cellCenter p w-targetCenterV2 p v w
  have hproj (u : R3) : project (side p) (u+d) = project (side p) u := by
    have hc := targetCenter_projects_v2 p v w
    ext c
    have he := congrFun hc c
    change ((u c + (cellCenter p w c-targetCenterV2 p v w c) : ℝ) : AddCircle (side p).val) = _
    simp only [AddCircle.coe_add, AddCircle.coe_sub]
    change (targetCenterV2 p v w c : AddCircle (side p).val) = (cellCenter p w c : AddCircle (side p).val) at he
    rw [he, sub_self, add_zero]
    rfl
  have hs : MeasurableSet {u | ENNReal.ofReal (0.9 : ℝ) ≤ pPlusV2 p E l u} :=
    measurableSet_le measurable_const hplus
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  have he : {u | ENNReal.ofReal (0.9 : ℝ) ≤ pPlusV2 p E l u} ∩ targetBoxV2 p v w =
      (fun u : R3 => u+d) ⁻¹'
        ({u | ENNReal.ofReal (0.9 : ℝ) ≤ pPlusV2 p E l u} ∩ cellBox p w) := by
    ext u
    have hb : u ∈ targetBoxV2 p v w ↔ u+d ∈ cellBox p w := by
      change (∀ c, _ ∧ _) ↔ ∀ c, _ ∧ _
      apply forall_congr'
      intro c
      change (_ ≤ u c ∧ u c < _) ↔
        (_ ≤ u c+(cellCenter p w c-targetCenterV2 p v w c) ∧
          u c+(cellCenter p w c-targetCenterV2 p v w c) < _)
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    simp only [mem_inter_iff, mem_setOf_eq, mem_preimage,
      pPlus_project_eq p E l (u+d) u (hproj u), hb]
  rw [he]
  exact measure_preimage_add_right (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.addHaar d _

theorem CrossSuccessIntersectionStatementV2_holds :
    SFLean.Full.Fix2.LTOR.CrossSuccessIntersectionStatementV2 := by
  intro hr hm hb hkernel p hp E hE i hi k hk hn j hj l hl ha ha'
  let v := anchor p E i
  let w := anchor p E k
  have hplus : Measurable (pPlusV2 p E l) := by
    change Measurable ((fun z : Exposed p × R3 => pPlusV2 p z.1 l z.2) ∘
      (fun u : R3 => (E,u)))
    exact (hm hb hkernel p hp i l).2.comp (measurable_const.prodMk measurable_id)
  let μ := euclideanLebesgue.restrict (targetBoxV2 p v w)
  have hμ : μ univ = 1 := by
    rw [Measure.restrict_apply_univ]
    exact box_measure _
  have hs : ENNReal.ofReal (0.99 : ℝ) ≤
      μ {u | ENNReal.ofReal (0.9 : ℝ) ≤ pMinusV2 p E i u} := by
    have hw : w ∈ targets p v := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hn.elim (fun h => Or.inl h.symm) Or.inr⟩
    apply (ha w hw).trans
    apply measure_mono
    intro u hu
    change ENNReal.ofReal (0.9 : ℝ) ≤ pMinusV2 p E i u * pPlusV2 p E j u at hu
    exact hu.trans ((mul_le_mul' le_rfl (hr p hp E i j u).2).trans_eq (mul_one _))
  have ht : ENNReal.ofReal (0.99 : ℝ) ≤
      μ {u | ENNReal.ofReal (0.9 : ℝ) ≤ pPlusV2 p E l u} := by
    rw [show μ = euclideanLebesgue.restrict (targetBoxV2 p v w) from rfl,
      plus_box_measure p E l v w hplus]
    have hw : w ∈ targets p w := by simp [targets]
    have ht := ha' w hw
    rw [targetBox_self_v2] at ht
    apply ht.trans
    apply measure_mono
    intro u hu
    change ENNReal.ofReal (0.9 : ℝ) ≤ pMinusV2 p E k u * pPlusV2 p E l u at hu
    exact hu.trans ((mul_le_mul' (hr p hp E k l u).1 le_rfl).trans_eq (one_mul _))
  exact overlap_bound μ hμ _ _ (measurableSet_le measurable_const hplus) hs ht

end SFLean.Full.W.F2LTO006
