module

public import SFLean.Full.Contrib.SUPT.Residuals

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SFLean.Full.Contrib.SUPT
open SFLean.Full.Challenge.V2.Stiffness

theorem native_density (q : Job) : SFLean.Full.Thermal.Slab.density (native q) = density q := rfl

theorem native_basic (s : SpatialData) (hs : GoodSpatial s) (q : Job)
    (hq : InRange s 3 q) : SFLean.Full.Thermal.Slab.basicRanges (native q) := by
  have hα : 0 < q.alpha := by
    have ha := hs.1.1.1
    have hb := hq.2.2.1
    linarith
  exact ⟨⟨q.K.val, hq.1, rfl⟩, hq.2.1,
    pow_pos (length q).property 3, lt_of_lt_of_le (by norm_num) hq.2.2.2.2.2.1,
    hα, q.T.property, q.t.property, hq.2.2.2.2.2.2.2, hq.2.2.2.2.2.2.1⟩

theorem ceil_mesh {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (hsmall : r^2 ≤ t) :
    0 < ⌈t/r^2⌉₊ ∧ r^2/2 ≤ t/⌈t/r^2⌉₊ ∧ t/⌈t/r^2⌉₊ ≤ r^2 := by
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hx : 1 ≤ t/r^2 := (le_div_iff₀ hr2).mpr (by simpa using hsmall)
  have hn : 0 < ⌈t/r^2⌉₊ := Nat.ceil_pos.mpr (div_pos ht hr2)
  have hnR : (0:ℝ) < ⌈t/r^2⌉₊ := by exact_mod_cast hn
  have hlow := Nat.le_ceil (t/r^2)
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ t/r^2)
  refine ⟨hn, (le_div_iff₀ hnR).mpr ?_, (div_le_iff₀ hnR).mpr ?_⟩
  · have hh : (⌈t/r^2⌉₊ : ℝ) ≤ 2*(t/r^2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hh hr2.le
    have hid : r^2*(t/r^2) = t := by field_simp
    rw [mul_left_comm (r^2) 2 (t/r^2), hid] at hmul
    nlinarith
  · nlinarith [(div_le_iff₀ hr2).mp hlow]

/-- All mesh and length-scale conditions are selected uniformly in the alpha window. -/
theorem scale_floor (s : SpatialData) (hs : GoodSpatial s) (t : Paths.Duration) (ht1 : t.val ≤ 1) :
    ∃ D0 : ℝ, 2 < D0 ∧ ∀ q, q.t = t → InRange s D0 q →
      SFLean.Full.Thermal.Slab.scaleRanges (spatial s) (native q) := by
  have hb : 0 < s.b := hs.1.1.2.2.2.2.2.1
  have ha : 0 < 2*s.alpha0 := by have h := hs.1.1.1; linarith
  have hinv : Tendsto (fun D : ℝ => D⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hrad : Tendsto (fun D : ℝ => (2*s.alpha0)/D) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_id
  have hcl : Tendsto (fun D : ℝ => s.b*D^(-(1/3):ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).const_mul s.b
  have hratio : Tendsto (fun D : ℝ => (2*s.alpha0)*D^(-(2/3):ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).const_mul (2*s.alpha0)
  obtain ⟨D0, hD0⟩ := eventually_atTop.1
    (((((tendsto_order.1 hinv).2 t.val t.property).and
      ((tendsto_order.1 hrad).2 t.val t.property)).and
      ((tendsto_order.1 hcl).2 (1/2) (by norm_num))).and
      ((tendsto_order.1 hratio).2 s.b hb))
  refine ⟨max 3 D0, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro q hqt hq
  have hD3 : 3 ≤ density q := (le_max_left _ _).trans hq.2.2.2.2.2.1
  have hD : 0 < density q := by linarith
  obtain ⟨⟨⟨hi, hr⟩, hclose⟩, hrat⟩ :=
    hD0 (density q) ((le_max_right _ _).trans hq.2.2.2.2.2.1)
  have hα : 0 < q.alpha := by have h := hs.1.1.1; have h' := hq.2.2.1; linarith
  let r := q.alpha/density q
  have hrpos : 0 < r := div_pos hα hD
  have hrsmall : r < t.val := (div_le_div_of_nonneg_right hq.2.2.2.1 hD.le).trans_lt hr
  have hrsq : r^2 ≤ t.val := by nlinarith [t.property]
  obtain ⟨hm, hmlo, hmhi⟩ := ceil_mesh t.property hrpos hrsq
  have heq : r = (q.alpha*density q^(-(2/3):ℝ))*density q^(-(1/3):ℝ) := by
    rw [mul_assoc, ← Real.rpow_add hD]
    rw [show (-(2/3):ℝ) + -(1/3) = -1 by norm_num, Real.rpow_neg_one]
    exact div_eq_mul_inv _ _
  have hradclose : r < s.b*density q^(-(1/3):ℝ) := by
    rw [heq]
    apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos hD _)
    exact (mul_le_mul_of_nonneg_right hq.2.2.2.1 (Real.rpow_pos_of_pos hD _).le).trans_lt hrat
  change (density q)⁻¹ < q.t.val ∧ 0 < ⌈q.t.val/r^2⌉₊ ∧
    r^2/2 ≤ q.t.val/⌈q.t.val/r^2⌉₊ ∧ q.t.val/⌈q.t.val/r^2⌉₊ ≤ r^2 ∧
    r < s.b*density q^(-(1/3):ℝ) ∧ s.b*density q^(-(1/3):ℝ) < 1/2
  rw [hqt]
  exact ⟨hi, hm, hmlo, hmhi, hradclose, hclose⟩

end SFLean.Full.Contrib.SUPT
