module

public import SFLean.W.AMM.Easy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AMM27
open SFLean.Full.Contrib SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Slab SFLean.Full.Defs.Paths

theorem boundedField_scale (g : Geometry) (W : R3 → ℝ) (hW : boundedField g W)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : boundedField g (fun x => u * W x) := by
  refine ⟨measurable_const.mul hW.1, fun x => ⟨mul_nonneg hu.1 (hW.2.1 x).1, ?_⟩, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (hW.2.1 x).2 hu.1).trans (by simpa using hu.2)
  · cases g with
    | torus L => intro x v; exact congrArg (u * ·) (hW.2.2 x v)
    | container U => trivial

theorem fieldEquilibrium_univ (q : Parameters) (J : ℕ) (W : R3 → ℝ)
    (hZ : 0 < fieldPartition q J W ∧ fieldPartition q J W < ⊤) :
    fieldEquilibrium q J W univ = 1 := by
  rw [fieldEquilibrium, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [mul_assoc]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hZ.1.ne'),
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast J.factorial_ne_zero))]
  exact ENNReal.inv_mul_cancel hZ.1.ne' hZ.2.ne

theorem measurableSet_inCell (g : Geometry) (v : Site) :
    MeasurableSet {x | inCell g v x} := by
  cases g with
  | torus L =>
    let : Fact (0 < L.val) := ⟨L.property⟩
    change MeasurableSet {x : R3 | ∀ c,
      ((AddCircle.measurableEquivIco L.val (-L.val / 2))
        (((x c - (v c : ℝ)) : ℝ) : AddCircle L.val)).val ∈ Ico (-1/2 : ℝ) (1/2)}
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro c
    apply measurableSet_Ico.preimage
    exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIco L.val (-L.val / 2)).measurable.comp
      (by fun_prop))
  | container U =>
    change MeasurableSet {x : R3 | ∀ c, x c - (v c : ℝ) ∈ Ico (-1/2 : ℝ) (1/2)}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun c => measurableSet_Ico.preimage (by fun_prop)

theorem count_eq_sum (g : Geometry) {J : ℕ} (v : Site) (X : Start J) :
    (count g v X : ℝ) = ∑ i : Fin J, if inCell g v (X i) then (1 : ℝ) else 0 := by
  simp only [count, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem measurable_count (g : Geometry) (J : ℕ) (v : Site) :
    Measurable (fun X : Start J => (count g v X : ℝ)) := by
  simp_rw [count_eq_sum]
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite ((measurableSet_inCell g v).preimage (measurable_pi_apply i))
    measurable_const measurable_const

theorem cellTotal_integrable_bound (q : Parameters) (C : ℝ)
    (hden : Thermal.Slab.FieldDensityStatement q C) (J : ℕ) (hJ : J ≤ q.N)
    (W : R3 → ℝ) (hW : boundedField q.geometry W) (B : Finset Site)
    (hB : latticeSet q.geometry B) (hC : 0 ≤ C) (hD : 0 ≤ density q) :
    Integrable (fun X : Start J => ∑ v ∈ B, (count q.geometry v X : ℝ))
      (fieldEquilibrium q J W) ∧
    (∫ X, ∑ v ∈ B, (count q.geometry v X : ℝ) ∂fieldEquilibrium q J W) ≤
      C * density q * B.card := by
  have hm : Measurable (fun X : Start J => ∑ v ∈ B, (count q.geometry v X : ℝ)) :=
    Finset.measurable_sum B fun v _ => measurable_count _ _ v
  have hn (X : Start J) : 0 ≤ ∑ v ∈ B, (count q.geometry v X : ℝ) := by positivity
  have hb := hden J hJ W hW B hB
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hn)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb

theorem finite_cell_cover (q : SUPT.Job) (hK : 100 ≤ q.K.val) (x : R3) :
    ∃ v : Fin 3 → Fin q.K.val, inCell (SUPT.native q).geometry (siteEmbedding q v) x := by
  let L := SUPT.length q
  let : Fact (0 < L.val) := ⟨L.property⟩
  have hc (c : Fin 3) : ∃ v : Fin q.K.val, ∃ u ∈ Ico (-1/2 : ℝ) (1/2),
      ((x c : ℝ) : AddCircle L.val) = (((v.val : ℝ) + u : ℝ) : AddCircle L.val) := by
    let z := AddCircle.equivIco L.val (-1/2) ((x c : ℝ) : AddCircle L.val)
    have h0 : 0 ≤ z.val + 1/2 := by linarith [z.property.1]
    have hzK : z.val + 1/2 < (q.K.val : ℝ) := by
      have hz := z.property.2
      change z.val < -1/2 + (q.K.val : ℝ) at hz
      linarith
    let n : ℕ := ⌊z.val + 1/2⌋₊
    have hn : n < q.K.val := (Nat.floor_lt h0).mpr hzK
    refine ⟨⟨n, hn⟩, z.val - n, ⟨?_, ?_⟩, ?_⟩
    · have hh := Nat.floor_le h0
      change (n : ℝ) ≤ z.val + 1/2 at hh
      linarith
    · have hh := Nat.lt_floor_add_one (z.val + 1/2)
      change z.val + 1/2 < (n : ℝ) + 1 at hh
      linarith
    · convert (show (z.val : AddCircle L.val) = ((x c : ℝ) : AddCircle L.val) from
        AddCircle.coe_equivIco).symm using 1
      congr 1
      ring
  choose v u hu hx using hc
  refine ⟨v, fun c => ?_⟩
  have hsub : (((x c - ((v c).val : ℝ)) : ℝ) : AddCircle L.val) =
      ((u c : ℝ) : AddCircle L.val) := by
    rw [AddCircle.coe_sub, hx c, AddCircle.coe_add]
    abel
  change (QuotientAddGroup.equivIcoMod L.property (-L.val / 2)
    (((x c - ((v c).val : ℝ)) : ℝ) : AddCircle L.val)).val ∈ Ico (-1/2 : ℝ) (1/2)
  rw [hsub, QuotientAddGroup.equivIcoMod_coe]
  have hL : (100 : ℝ) ≤ L.val := by
    change (100 : ℝ) ≤ (q.K.val : ℝ)
    exact_mod_cast hK
  have huL : u c ∈ Ico (-L.val / 2) (-L.val / 2 + L.val) :=
    ⟨by linarith [(hu c).1], by linarith [(hu c).2]⟩
  simpa only [(toIcoMod_eq_self L.property).mpr huL] using hu c

theorem fieldDensity_coefficient_nonneg (q : SUPT.Job) (hK : 100 ≤ q.K.val)
    (hN : 0 < q.N) (C : ℝ) (hden : Thermal.Slab.FieldDensityStatement (SUPT.native q) C)
    (hZ : CanonicalPositivityStatement (SUPT.native q)) : 0 ≤ C := by
  by_contra hC
  have hC' : C < 0 := lt_of_not_ge hC
  have hW : boundedField (SUPT.native q).geometry (fun _ => (0 : ℝ)) :=
    ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => rfl⟩
  let B := sites q (Finset.univ : Finset (Fin 3 → Fin q.K.val))
  have hb := hden q.N le_rfl _ hW B (SFLean.Full.W.AMM.sites_lattice q _)
  have hsum (X : Start q.N) : (1 : ℝ) ≤ ∑ v ∈ B, (count (SUPT.native q).geometry v X : ℝ) := by
    obtain ⟨v, hv⟩ := finite_cell_cover q hK (X ⟨0, hN⟩)
    have hvB : siteEmbedding q v ∈ B := Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩
    have hvcount : 1 ≤ count (SUPT.native q).geometry (siteEmbedding q v) X := by
      rw [count, Finset.one_le_card]
      exact ⟨⟨0, hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    exact (by exact_mod_cast hvcount : (1 : ℝ) ≤ (count (SUPT.native q).geometry
      (siteEmbedding q v) X : ℝ)).trans
      (Finset.single_le_sum (fun w _ => (Nat.cast_nonneg (count (SUPT.native q).geometry w X) :
        (0 : ℝ) ≤ _)) hvB)
  have hlow : (1 : ℝ≥0∞) ≤ ∫⁻ X, ENNReal.ofReal
      (∑ v ∈ B, (count (SUPT.native q).geometry v X : ℝ))
        ∂fieldEquilibrium (SUPT.native q) q.N (fun _ => 0) := by
    calc
      _ = ∫⁻ _X, (1 : ℝ≥0∞) ∂fieldEquilibrium (SUPT.native q) q.N (fun _ => 0) := by
        simp [fieldEquilibrium_univ _ _ _ (hZ q.N le_rfl _ hW)]
      _ ≤ _ := lintegral_mono fun X => by simpa using ENNReal.ofReal_le_ofReal (hsum X)
  have hD : 0 ≤ density (SUPT.native q) := (SUPT.density_pos q hN).le
  have hneg : C * density (SUPT.native q) * B.card ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC'.le hD) (Nat.cast_nonneg _)
  rw [ENNReal.ofReal_of_nonpos hneg] at hb
  exact (by norm_num : ¬(1 : ℝ≥0∞) ≤ 0) (hlow.trans hb)

end SFLean.Full.W.AMM27
