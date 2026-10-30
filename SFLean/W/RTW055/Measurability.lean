module

public import SFLean.Full.Routes.NominalNodes
public import SFLean.Full.Routes.DonorProofs

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW055
open SFLean.Full.Routes

theorem revealed_mono {u v : ℕ} (huv : u ≤ v) : revealed u ≤ revealed v := by
  unfold revealed
  refine iSup_le fun q => iSup_le fun hq => ?_
  exact le_iSup_of_le q (le_iSup_of_le (lt_of_lt_of_le hq huv) le_rfl)

theorem revealed_le (u : ℕ) : revealed u ≤ (inferInstance : MeasurableSpace Noise) := by
  unfold revealed
  exact iSup_le fun q => iSup_le fun _ => (measurable_pi_apply q).comap_le

theorem measurable_position_past (u s : ℕ) (hs : s ≤ u) (j : Fin 2) :
    Measurable[revealed u] (fun ω => position ω j s) := by
  let : MeasurableSpace Noise := revealed u
  unfold position
  apply Finset.measurable_sum
  intro i hi
  unfold velocity
  apply Measurable.const_mul
  apply Measurable.tsum
  intro l
  apply Measurable.const_mul
  unfold uniform
  have hblock : i / 2^l * 2^l < u :=
    lt_of_le_of_lt (Nat.div_mul_le_self i (2^l))
      (lt_of_lt_of_le (Finset.mem_range.mp hi) hs)
  have hcoord : Measurable[revealed u] (fun ω : Noise => ω (j,l,i/2^l)) := by
    apply measurable_iff_comap_le.mpr
    unfold revealed
    exact le_iSup_of_le (j,l,i/2^l) (le_iSup_of_le hblock le_rfl)
  exact (measurable_subtype_coe.comp hcoord).const_mul 2 |>.sub_const 1

theorem measurable_windingBase (K s : ℕ) :
    Measurable (fun ω : WindingSeed K => windingBase K ω s) := by
  have hp (j : Fin 2) : Measurable (fun ω : WindingSeed K =>
      position ω.2 j (min s (K-s))) :=
    (OAI.HardSphere.DyadicSkeleton.measurable_position j _).comp measurable_snd
  exact (measurable_of_countable (fun p : (Fin K × Fin K) × (ℤ × ℤ) =>
    ofInt ![(s:ℤ), (p.1.1.val:ℤ) + p.2.1, (p.1.2.val:ℤ) + p.2.2])).comp
      (measurable_fst.prodMk ((hp 0).floor.prodMk (hp 1).floor))

theorem measurable_winding (K : ℕ) :
    @Measurable (WindingSeed K) (List (Cell K)) inferInstance ⊤ (winding K) := by
  let : MeasurableSpace (List Vertex) := ⊤
  let : MeasurableSpace (List (Cell K)) := ⊤
  have hstep (s : ℕ) : Measurable (fun ω : WindingSeed K =>
      (refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast) :=
    (measurable_of_countable (fun p : Vertex × Vertex => (refine p.1 p.2).dropLast)).comp
      ((measurable_windingBase K s).prodMk (measurable_windingBase K (s+1)))
  have hflat (ts : List ℕ) : Measurable (fun ω : WindingSeed K =>
      ts.flatMap fun s => (refine (windingBase K ω s)
        (windingBase K ω (s+1))).dropLast) := by
    induction ts with
    | nil => exact measurable_const
    | cons t ts ih =>
      exact (measurable_of_countable (fun p : List Vertex × List Vertex =>
        p.1 ++ p.2)).comp ((hstep t).prodMk ih)
  have hend : Measurable (fun ω : WindingSeed K => [windingBase K ω K]) :=
    (measurable_of_countable (fun x : Vertex => [x])).comp (measurable_windingBase K K)
  have hlift : Measurable (windingLift K) :=
    (measurable_of_countable (fun p : List Vertex × List Vertex => p.1 ++ p.2)).comp
      ((hflat (List.range K)).prodMk hend)
  exact (measurable_of_countable (fun P : List Vertex => P.dropLast.map (project K))).comp hlift

theorem winding_past_mono (K R Rc : ℕ) {u v : ℕ} (huv : u ≤ v) :
    (windingTests K R Rc).past u ≤ (windingTests K R Rc).past v := by
  exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (revealed_mono huv))

theorem winding_past_le (K R Rc u : ℕ) :
    (windingTests K R Rc).past u ≤
      (inferInstance : MeasurableSpace (WindingSeed K × WindingSeed K)) := by
  apply sup_le
  · exact (measurable_fst.fst.prodMk measurable_snd).comap_le
  · exact (MeasurableSpace.comap_mono (revealed_le u)).trans
      measurable_fst.snd.comap_le

theorem measurable_project_base {Ω : Type} [MeasurableSpace Ω] (K t : ℕ)
    (root : Ω → Fin K × Fin K) (a b : Ω → ℤ)
    (hr : Measurable root) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun z => project K
      (ofInt ![(t:ℤ), (root z).1.val + a z, (root z).2.val + b z])) := by
  have hbase : Measurable (fun z =>
      ofInt ![(t:ℤ), (root z).1.val + a z, (root z).2.val + b z]) :=
    (measurable_of_countable (fun p : (Fin K × Fin K) × (ℤ × ℤ) =>
      ofInt ![(t:ℤ), (p.1.1.val:ℤ) + p.2.1, (p.1.2.val:ℤ) + p.2.2])).comp
        (hr.prodMk (ha.prodMk hb))
  exact (measurable_of_countable (project K)).comp hbase

theorem measurable_winding_test_at (K R Rc u t : ℕ) (ht : min t (K-t) ≤ u) :
    Measurable[(windingTests K R Rc).past u] (fun z =>
      hardTest (R+1) (winding K z.2) (project K (windingBase K z.1 t))) ∧
    Measurable[(windingTests K R Rc).past u] (fun z =>
      softTest Rc (winding K z.2) (project K (windingBase K z.1 t))) := by
  let : MeasurableSpace (WindingSeed K × WindingSeed K) := (windingTests K R Rc).past u
  let : MeasurableSpace (List (Cell K)) := ⊤
  have hfixed : Measurable (fun z : WindingSeed K × WindingSeed K => (z.1.1,z.2)) :=
    measurable_iff_comap_le.mpr le_sup_left
  have hnoise : Measurable[(windingTests K R Rc).past u, revealed u]
      (fun z : WindingSeed K × WindingSeed K => z.1.2) :=
    measurable_iff_comap_le.mpr le_sup_right
  have hp (j : Fin 2) : Measurable (fun z : WindingSeed K × WindingSeed K =>
      ⌊position z.1.2 j (min t (K-t))⌋) :=
    ((measurable_position_past u _ ht j).comp hnoise).floor
  have hbase : Measurable (fun z : WindingSeed K × WindingSeed K =>
      project K (windingBase K z.1 t)) := by
    unfold windingBase
    exact measurable_project_base K t
      (fun z : WindingSeed K × WindingSeed K => z.1.1)
      (fun z => ⌊position z.1.2 0 (min t (K-t))⌋)
      (fun z => ⌊position z.1.2 1 (min t (K-t))⌋) hfixed.fst (hp 0) (hp 1)
  have hother : Measurable (fun z : WindingSeed K × WindingSeed K => winding K z.2) :=
    (measurable_winding K).comp hfixed.snd
  have hpair : Measurable (fun z : WindingSeed K × WindingSeed K =>
      (winding K z.2, project K (windingBase K z.1 t))) := hother.prodMk hbase
  constructor
  · simpa only [Function.comp_def] using
      (measurable_of_countable (fun p : List (Cell K) × Cell K =>
        hardTest (R+1) p.1 p.2)).comp hpair
  · simpa only [Function.comp_def] using
      (measurable_of_countable (fun p : List (Cell K) × Cell K =>
        softTest Rc p.1 p.2)).comp hpair

theorem measurable_winding_tests (K R Rc u : ℕ) :
    Measurable[(windingTests K R Rc).past u] ((windingTests K R Rc).hard u) ∧
    Measurable[(windingTests K R Rc).past u] ((windingTests K R Rc).soft u) := by
  constructor
  · apply Measurable.div_const
    apply Finset.measurable_sum
    intro t ht
    apply (measurable_winding_test_at K R Rc u t ?_).1
    rcases (show t = u ∨ t = K-u by simpa using ht) with rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (by omega)
  · apply Measurable.div_const
    apply Finset.measurable_sum
    intro t ht
    apply (measurable_winding_test_at K R Rc u t ?_).2
    rcases (show t = u ∨ t = K-u by simpa using ht) with rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (by omega)

theorem windingLaw_probability (K : ℕ) (hK : 20 ≤ K) :
    IsProbabilityMeasure (windingLaw K) := by
  let : NeZero K := ⟨by omega⟩
  have : IsProbabilityMeasure noiseLaw := noiseLaw_proved.1
  have : IsProbabilityMeasure (uniformFinite : Measure (Fin K × Fin K)) := by
    apply isProbabilityMeasure_iff.mpr
    simp only [uniformFinite, Measure.smul_apply, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      smul_eq_mul, ENat.toENNReal_mul]
    simp only [ENat.toENNReal_coe]
    have hK0 : (K:ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact ENNReal.inv_mul_cancel (mul_ne_zero hK0 hK0) (by finiteness)
  change IsProbabilityMeasure (uniformFinite.prod noiseLaw)
  infer_instance

end SFLean.Full.W.RTW055
