module

public import SFLean.Full.Contrib.CC01.NormalCloseCycles

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace SFLean.Full.Contrib.CC01
open SFLean.Full.Normal

theorem normal_first_winding_eq (N : ℕ) (L : SFLean.Full.Defs.Paths.Length) :
    SFLean.Full.Challenge.V2.Normal.firstWinding N L =
      (fun s : SFLean.Full.Defs.Paths.Sample N L => SFLean.Full.Defs.Paths.winding N L s 0) := rfl

/-- Convert the real event bound using the finite path probability law. -/
theorem normal_event_bound (N : ℕ) (L : SFLean.Full.Defs.Paths.Length)
    (a T C : ℝ) (_hT : 0 < T) (ha : 0 < a)
    (hne : (SFLean.Full.Defs.Paths.allowed N L a).Nonempty)
    (hbound : PhysicalProbability N L a T ≤ C) :
    SFLean.Full.Defs.Paths.bose N L a (durationOfReal T⁻¹)
      {s | SFLean.Full.Defs.Paths.winding N L s ≠ 0} ≤ ENNReal.ofReal C := by
  let := SFLean.Full.W.NIX001.PathProbabilityStatement_holds N L a
    (durationOfReal T⁻¹) ha hne
  have hf : SFLean.Full.Defs.Paths.bose N L a (durationOfReal T⁻¹)
      {s | SFLean.Full.Defs.Paths.winding N L s ≠ 0} ≠ ⊤ := measure_ne_top _ _
  calc
    _ = ENNReal.ofReal (PhysicalProbability N L a T) :=
      (ENNReal.ofReal_toReal hf).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbound

/-- The public finite constants and quantifier order from the native headline. -/
theorem normal_public_finite (hmain : ThmMainNormalStatement) :
    SFLean.Full.Challenge.V2.Normal.ThmMainNormalFiniteStatement := by
  intro ε a ρ hε hε1 ha hρ hd N L hN hL hρL
  simp only [SFLean.Full.Challenge.V2.Correspondence.NormalOperators.superfluidFraction_eq,
    SFLean.Full.Challenge.V2.Correspondence.NormalOperators.torusAllowed_eq,
    SFLean.Full.Challenge.V2.Correspondence.NormalPaths.bose_eq,
    SFLean.Full.Challenge.V2.Correspondence.NormalPaths.winding_eq]
  have hreg : SFLean.Normal.NormalRegime ε a ρ N (fun k => (L k).val) :=
    ⟨hε, hε1, ha, hρ, hd, hN, hL, hρL⟩
  obtain ⟨⟨B, hB, hb⟩, _⟩ := hmain ε a ρ N L hreg
  obtain ⟨C, hC, hc⟩ := SFLean.Normal.normal_side_length_threshold
    (fun k => (L k).val) (fun k => 0 < N k) (hN.eventually (eventually_gt_atTop 0))
  refine ⟨max B C, lt_of_lt_of_le hB (le_max_left _ _), ?_⟩
  intro k hk
  have hkb := (le_max_left B C).trans hk
  have hn := hc k ((le_max_right B C).trans hk)
  refine ⟨hn, (hb k hkb _ le_rfl).1, ?_⟩
  intro T hT
  have hh := hb k hkb T.val hT
  have ht : durationOfReal T.val = T := durationOfReal_coe T
  have hβ : durationOfReal T.val⁻¹ = SFLean.Full.Challenge.V2.Normal.duration T := by
    apply Subtype.ext
    simp [durationOfReal, inv_pos.mpr T.property, SFLean.Full.Challenge.V2.Normal.duration]
  constructor
  · intro hn'
    simpa only [response, dite_eq_left hn', lengthOfReal_coe, ht,
      SFLean.Normal.normalFsBound, SFLean.Full.Challenge.V2.Normal.responseBound,
      Real.rpow_eq_pow] using hh.2.2.1
  · simpa only [hβ, SFLean.Normal.normalProbBound,
      SFLean.Full.Challenge.V2.Normal.windingProbabilityBound, Real.rpow_eq_pow] using normal_event_bound (N k) (L k) a T.val
      (SFLean.Normal.normalProbBound ε (L k).val T.val) T.property ha hh.1 hh.2.2.2

/-- Uniform response convergence with a side-length threshold. -/
theorem normal_public_uniform_response (hmain : ThmMainNormalStatement) :
    SFLean.Full.Challenge.V2.Normal.ThmMainNormalUniformResponseStatement := by
  intro ε a ρ hε hε1 ha hρ hd N L hN hL hρL δ hδ
  simp only [SFLean.Full.Challenge.V2.Correspondence.NormalOperators.superfluidFraction_eq]
  have hreg : SFLean.Normal.NormalRegime ε a ρ N (fun k => (L k).val) :=
    ⟨hε, hε1, ha, hρ, hd, hN, hL, hρL⟩
  have hu := (hmain ε a ρ N L hreg).2.1
  have he := (Metric.tendstoUniformlyOn_iff.mp hu) δ hδ
  have hev : ∀ᶠ k in atTop, 0 < N k ∧ ∀ T ∈ Ici (SFLean.Normal.tHi ε ρ),
      |response (N k) (L k).val a T| < δ := by
    filter_upwards [hN.eventually (eventually_gt_atTop 0), he] with k hk hb
    refine ⟨hk, ?_⟩
    intro T hT
    simpa only [Real.dist_eq, zero_sub, abs_neg] using hb T hT
  obtain ⟨B, hB, hb⟩ := SFLean.Normal.normal_side_length_threshold (fun k => (L k).val) _ hev
  refine ⟨B, hB, ?_⟩
  intro k hk
  refine ⟨(hb k hk).1, ?_⟩
  intro T hT hn
  simpa only [response, dite_eq_left hn, lengthOfReal_coe, durationOfReal_coe] using
    (hb k hk).2 T.val hT

/-- Uniform variance convergence, retaining the first-coordinate L2 conclusion. -/
theorem normal_public_uniform_variance (hmain : ThmMainNormalStatement) :
    SFLean.Full.Challenge.V2.Normal.ThmMainNormalUniformVarianceStatement := by
  intro ε a ρ hε hε1 ha hρ hd N L hN hL hρL δ hδ
  simp only [normal_first_winding_eq,
    SFLean.Full.Challenge.V2.Correspondence.NormalPaths.bose_eq,
    SFLean.Full.Challenge.V2.Correspondence.NormalPaths.variance_eq,
    SFLean.Full.Defs.Paths.variance]
  have hreg : SFLean.Normal.NormalRegime ε a ρ N (fun k => (L k).val) :=
    ⟨hε, hε1, ha, hρ, hd, hN, hL, hρL⟩
  obtain ⟨⟨C, hC, hc⟩, _, hu⟩ := hmain ε a ρ N L hreg
  have he := (Metric.tendstoUniformlyOn_iff.mp hu) δ hδ
  have hev : ∀ᶠ k in atTop, ∀ T ∈ Ici (SFLean.Normal.tHi ε ρ),
      |PhysicalVariance (N k) (L k) a T| < δ := by
    filter_upwards [he] with k hb
    intro T hT
    simpa only [Real.dist_eq, zero_sub, abs_neg] using hb T hT
  obtain ⟨B, hB, hb⟩ := SFLean.Normal.normal_side_length_threshold (fun k => (L k).val) _ hev
  refine ⟨max B C, lt_of_lt_of_le hB (le_max_left _ _), ?_⟩
  intro k hk T hT
  have hβ : durationOfReal T.val⁻¹ = SFLean.Full.Challenge.V2.Normal.duration T := by
    apply Subtype.ext
    simp [durationOfReal, inv_pos.mpr T.property, SFLean.Full.Challenge.V2.Normal.duration]
  refine ⟨?_, ?_⟩
  · simpa only [PhysicalMemLp, hβ] using (hc k ((le_max_right B C).trans hk) T.val hT).2.1
  · simpa only [PhysicalVariance, hβ] using hb k ((le_max_left B C).trans hk) T.val hT

theorem normal_public_main (hmain : ThmMainNormalStatement) :
    SFLean.Full.Challenge.V2.Normal.ThmMainNormalStatement :=
  ⟨normal_public_finite hmain, normal_public_uniform_response hmain,
    normal_public_uniform_variance hmain⟩

end SFLean.Full.Contrib.CC01
