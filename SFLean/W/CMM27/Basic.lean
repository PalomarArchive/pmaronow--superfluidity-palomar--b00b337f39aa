module

public import SFLean.Full.Contrib.CMM.TraceLeaves
public import SFLean.W.AMM27.Expectation

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CMM27
open SFLean.Full.Contrib SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Slab SFLean.Full.Defs.Paths

theorem cell_cover (g : Geometry) (hg : geometricRanges g) (x : R3) :
    ∃ v : Site, latticeSet g {v} ∧ inCell g v x := by
  cases g with
  | torus L =>
    obtain ⟨K, hK, hL⟩ := hg
    let q : SUPT.Job := ⟨⟨K, by omega⟩, 1, 1, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
    have he : (SUPT.native q).geometry = Geometry.torus L := by
      exact congrArg Geometry.torus (Subtype.ext hL.symm)
    obtain ⟨v, hv⟩ := AMM27.finite_cell_cover q hK x
    refine ⟨AMM.siteEmbedding q v, ?_, ?_⟩
    · rw [← he]
      intro w hw c
      have hw' : w = AMM.siteEmbedding q v := Finset.mem_singleton.mp hw
      subst w
      exact ⟨by change (0 : ℤ) ≤ ((v c).val : ℤ); positivity, by
        change ((v c).val : ℝ) < (K : ℝ)
        exact_mod_cast (v c).isLt⟩
    · simpa only [he] using hv
  | container U =>
    refine ⟨fun c => ⌊x c + 1/2⌋, trivial, fun c => ?_⟩
    have hlo := Int.floor_le (x c + 1/2)
    have hhi := Int.lt_floor_add_one (x c + 1/2)
    constructor <;> linarith

theorem fieldDensity_coefficient_nonneg (q : Parameters) (hq : basicRanges q)
    (C : ℝ) (hden : Thermal.Slab.FieldDensityStatement q C)
    (hZ : CanonicalPositivityStatement q) : 0 ≤ C := by
  by_contra hC
  have hW : boundedField q.geometry (fun _ => (0 : ℝ)) := by
    refine ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    cases q.geometry <;> simp
  let μ := fieldEquilibrium q q.N (fun _ => 0)
  have hμ : μ univ = 1 := AMM27.fieldEquilibrium_univ _ _ _ (hZ q.N le_rfl _ hW)
  have hneg : C * density q ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hC))
      (le_trans (by norm_num) hq.2.2.2.1.le)
  have hzero (v : Site) :
      ∀ᵐ X ∂μ, latticeSet q.geometry {v} → count q.geometry v X = 0 := by
    by_cases hv : latticeSet q.geometry {v}
    · have hb := hden q.N le_rfl _ hW {v} hv
      have hz : (∫⁻ X, ENNReal.ofReal (count q.geometry v X : ℝ) ∂μ) = 0 := by
        apply le_antisymm ?_ (by positivity)
        simpa only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one,
          ENNReal.ofReal_of_nonpos hneg] using hb
      have hae := (lintegral_eq_zero_iff (AMM27.measurable_count q.geometry q.N v).ennreal_ofReal).mp hz
      filter_upwards [hae] with X hX
      intro _
      have hreal := ENNReal.ofReal_eq_zero.mp hX
      exact_mod_cast le_antisymm hreal (Nat.cast_nonneg (count q.geometry v X))
    · exact Filter.Eventually.of_forall fun _ h => (hv h).elim
  have hfalse : ∀ᵐ X ∂μ, False := by
    filter_upwards [ae_all_iff.mpr hzero] with X hX
    obtain ⟨v, hv, hin⟩ := cell_cover q.geometry hq.1 (X ⟨0, hq.2.1⟩)
    have hcount : 1 ≤ count q.geometry v X := by
      rw [count, Finset.one_le_card]
      exact ⟨⟨0, hq.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩⟩
    have hz := hX v hv
    omega
  have hμ0 : μ univ = 0 := by simpa using (ae_iff.mp hfalse)
  exact one_ne_zero (hμ.symm.trans hμ0)

end SFLean.Full.W.CMM27
