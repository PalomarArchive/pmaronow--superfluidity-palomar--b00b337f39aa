module

public import SFLean.Full.Normal.InsertionAssembly
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

/-! Carrier changes preserve the physical variance and nonzero-winding event. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace SFLean.Full.Normal
open SFLean.Full.Defs.Paths

theorem integerVector_eq_zero_iff (k : Fin 3 → ℤ) : integerVector k = 0 ↔ k = 0 := by
  constructor
  · intro h
    funext c
    have hc := congrArg (fun v : R3 => v c) h
    change (k c : ℝ) = 0 at hc
    exact_mod_cast hc
  · rintro rfl
    ext c
    simp [integerVector]

theorem carrier_transport (C : CycleMap) : CarrierTransportAssemblyStatement C := by
  intro hint hmgf N L a T _hT hstd
  let μ := bose N L a (durationOfReal T⁻¹)
  let w : CommonSample → (Fin 3 → ℤ) := fun s => integerWinding N L (decode N L s)
  let f : CommonSample → ℝ := fun s => (w s 0 : ℝ)
  have hW : Measurable w := by
    have hh := (hmgf N L.val a T⁻¹ hstd).1
    dsimp only [gas] at hh
    rwa [lengthOfReal_coe] at hh
  have hf : Measurable f :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      ((measurable_pi_apply 0).comp hW)
  have he : Measurable (embed N L) := embed_measurable N L
  have hW1 : SFLean.Normal.W1 (gas C) N L.val a T⁻¹ = f := by
    funext s
    change (integerWinding N (lengthOfReal L.val) (decode N (lengthOfReal L.val) s) 0 : ℝ) = _
    rw [lengthOfReal_coe]
  rw [hW1]
  dsimp only [gas]
  rw [lengthOfReal_coe]
  change (PhysicalMemLp N L a T ↔ MemLp f 2 (μ.map (embed N L))) ∧
    PhysicalVariance N L a T = ProbabilityTheory.variance f (μ.map (embed N L)) ∧
    PhysicalProbability N L a T = (μ.map (embed N L)).real {s | w s ≠ 0}
  have hfembed : (f ∘ embed N L) = fun s => (integerWinding N L s 0 : ℝ) := by
    funext s
    dsimp [f, w]
    rw [decode_embed]
  have hcoord : (fun s => (integerWinding N L s 0 : ℝ)) =ᵐ[μ]
      (fun s => winding N L s 0) := by
    filter_upwards [hint N L a (durationOfReal T⁻¹)] with s hs
    exact (congrArg (fun v : R3 => v 0) hs).symm
  have hfcoord : (f ∘ embed N L) =ᵐ[μ] (fun s => winding N L s 0) :=
    hfembed ▸ hcoord
  have hmem : MemLp f 2 (μ.map (embed N L)) ↔ PhysicalMemLp N L a T :=
    (memLp_map_measure_iff hf.aestronglyMeasurable he.aemeasurable).trans
      (memLp_congr_ae hfcoord)
  refine ⟨hmem.symm, ?_, ?_⟩
  · change ProbabilityTheory.variance (fun s => winding N L s 0) μ =
      ProbabilityTheory.variance f (μ.map (embed N L))
    rw [ProbabilityTheory.variance_map hf.aemeasurable he.aemeasurable]
    exact ProbabilityTheory.variance_congr hfcoord.symm
  · have hmset : MeasurableSet {s | w s ≠ 0} :=
      hW (measurableSet_singleton (0 : Fin 3 → ℤ)).compl
    have hevent : {s | integerWinding N L s ≠ 0} =ᵐ[μ] {s | winding N L s ≠ 0} := by
      filter_upwards [hint N L a (durationOfReal T⁻¹)] with s hs
      rw [hs]
      exact propext (not_congr (integerVector_eq_zero_iff _)).symm
    change μ.real {s | winding N L s ≠ 0} = (μ.map (embed N L)).real {s | w s ≠ 0}
    simp only [Measure.real]
    rw [Measure.map_apply he hmset]
    have hpre : (embed N L) ⁻¹' {s | w s ≠ 0} = {s | integerWinding N L s ≠ 0} := by
      ext s
      change (integerWinding N L (decode N L (embed N L s)) ≠ 0) ↔ _
      rw [decode_embed]
      rfl
    rw [hpre]
    exact congrArg ENNReal.toReal (measure_congr hevent.symm)

theorem headline_transport (C : CycleMap) : L4HeadlineTransportStatement C := by
  intro htrans hmain ε a ρ N L hreg
  have hthi : 0 < SFLean.Normal.tHi ε ρ := by
    have hε := hreg.1
    have hρ := hreg.2.2.2.1
    unfold SFLean.Normal.tHi
    positivity
  obtain ⟨hb, hu⟩ := hmain ε a ρ N (fun k => (L k).val) hreg
  obtain ⟨L₀, hL₀, hb⟩ := hb
  have hL := hreg.2.2.2.2.2.2.1
  refine ⟨⟨L₀, hL₀, ?_⟩, ?_⟩
  · intro k hk T hT
    have hh := hb k hk T hT
    have ht := htrans (N k) (L k) a T (hthi.trans_le hT) hh.1
    refine ⟨?_, ht.1.mpr hh.2.1, hh.2.2.1, ?_⟩
    · have hne := hh.1.2.2.2.2
      change (allowed (N k) (lengthOfReal (L k).val) a).Nonempty at hne
      rwa [lengthOfReal_coe] at hne
    · rw [ht.2.2]
      exact hh.2.2.2
  · refine ⟨hu.1, hu.2.congr ?_⟩
    filter_upwards [hL.eventually (eventually_ge_atTop L₀)] with k hk
    intro T hT
    exact (htrans (N k) (L k) a T (hthi.trans_le hT) (hb k hk T hT).1).2.1.symm

theorem response_l4 (C : CycleMap) (hresponse : ResponseIdentityStatement)
    (htrans : CarrierTransportStatement C) : L4ResponseStatement C := by
  intro N L a β hstd
  have hLval : (lengthOfReal L).val = L := by simp [lengthOfReal, hstd.2.1]
  have hT : 0 < β⁻¹ := inv_pos.mpr hstd.2.2.2.1
  have hs : SFLean.Normal.Std (gas C) N (lengthOfReal L).val a (β⁻¹)⁻¹ := by
    simpa only [inv_inv, hLval] using hstd
  have ht := htrans N (lengthOfReal L) a β⁻¹ hT hs
  have hr := (hresponse N (Nat.lt_of_lt_of_le Nat.zero_lt_one hstd.1)
    (lengthOfReal L) a β⁻¹ hstd.2.2.1 hT hstd.2.2.2.2).2.2
  rw [inv_inv, hLval] at ht
  rw [hLval, ht.2.1] at hr
  exact hr

end SFLean.Full.Normal
