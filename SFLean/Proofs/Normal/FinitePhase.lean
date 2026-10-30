module

public import SFLean.Proofs.Normal.FinitePhase_Sums
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! Theorem 4.5: finite-box probability, response, and variance estimates. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SFLean.Normal

theorem finite_phase_sector_integral {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → Z3) (hf : Measurable f) :
    (∫⁻ x, (if f x = 0 then (0 : ℝ≥0∞) else 1) ∂μ) =
      ∑' k : Z3, if k = 0 then 0 else μ {x | f x = k} := by
  classical
  have hset : MeasurableSet {x | f x ≠ 0} := (hf (measurableSet_singleton 0)).compl
  have hi : (fun x => if f x = 0 then (0 : ℝ≥0∞) else 1) =
      {x | f x ≠ 0}.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    by_cases hx : f x = 0 <;> simp [hx]
  rw [hi, lintegral_indicator_fun_one hset]
  have ht := tsum_measure_preimage_singleton (μ := μ)
    (Set.to_countable {k : Z3 | k ≠ 0})
    (fun k _ => hf (measurableSet_singleton k))
  change (∑' k : {k : Z3 | k ≠ 0}, μ {x | f x = k}) = μ {x | f x ≠ 0} at ht
  rw [← ht, tsum_subtype {k : Z3 | k ≠ 0} (fun k => μ {x | f x = k})]
  apply tsum_congr
  intro k
  by_cases hk : k = 0 <;> simp [Set.indicator, hk]

theorem finite_phase_count_le_test {α : Type} (w : α → Z3) (F : α → ℝ≥0∞)
    (hF : ∀ c, (if w c = 0 then 0 else 1) ≤ F c) (s : Multiset α) :
    ((s.filter (fun c => w c ≠ 0)).card : ℝ≥0∞) ≤ (s.map F).sum := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons c s ih =>
    by_cases hc : w c = 0
    · simpa [hc] using ih.trans (le_add_of_nonneg_left (show 0 ≤ F c from bot_le))
    · simpa [hc, add_comm] using add_le_add (hF c) ih

theorem finite_phase_nonzero_has_cycle {α : Type} (w : α → Z3) (s : Multiset α)
    (h : (s.map w).sum ≠ 0) : 1 ≤ (s.filter (fun c => w c ≠ 0)).card := by
  classical
  by_contra hc
  have hz : s.filter (fun c => w c ≠ 0) = 0 := by
    apply Multiset.card_eq_zero.mp
    omega
  have hw : ∀ c ∈ s, w c = 0 := by
    intro c hc
    by_contra hn
    have : c ∈ s.filter (fun c => w c ≠ 0) := Multiset.mem_filter.mpr ⟨hc, hn⟩
    simpa [hz] using this
  apply h
  apply Multiset.sum_eq_zero
  intro x hx
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hx
  exact hw c hc

theorem finite_phase_probability_le_count (G : TorusGas) (hI : NormalImports G)
    (N : ℕ) (L a β : ℝ) (hs : Std G N L a β) :
    G.μ N L a β {ω | G.W N L a β ω ≠ 0} ≤
      ∫⁻ ω, (windingCount G N L a β ω : ℝ≥0∞) ∂(G.μ N L a β) := by
  classical
  have hmeas : MeasurableSet {ω | G.W N L a β ω ≠ 0} :=
    ((hI.mgf N L a β hs).1 (measurableSet_singleton 0)).compl
  rw [← lintegral_indicator_one hmeas]
  apply lintegral_mono_ae
  filter_upwards [hI.winding N L a β hs] with ω hω
  by_cases hw : G.W N L a β ω = 0
  · simp [hw]
  · simp only [Set.indicator_of_mem (show ω ∈ {ω | G.W N L a β ω ≠ 0} from hw),
      Pi.one_apply]
    exact_mod_cast finite_phase_nonzero_has_cycle (fun c => G.loopWind c.1 L β c.2)
      (G.cycles N L a β ω) (by rwa [← hω])

theorem finite_phase_cycle_bound (G : TorusGas) (hI : NormalImports G)
    (hr : LemNormalRatioConsequenceStatement G) (N : ℕ) (L a β : ℝ)
    (hs : Std G N L a β) (hε : epsEx N L a < 1) :
    (∫⁻ ω, (windingCount G N L a β ω : ℝ≥0∞) ∂(G.μ N L a β)) ≤
      ∑ m ∈ Finset.Icc 1 N, ENNReal.ofReal (fug N L a β ^ m / m) *
        ∑' k : Z3, if k = 0 then 0 else
          ENNReal.ofReal (L ^ 3 * heat (m * β) (L ^ 2 * zsq k)) := by
  classical
  let F : ∀ m, G.Loop m L β → ℝ≥0∞ := fun m ℓ =>
    if m = 0 then 1 else if G.loopWind m L β ℓ = 0 then 0 else 1
  have hF : ∀ m, Measurable (F m) := by
    intro m
    by_cases hm : m = 0
    · simp [F, hm]
    · have hw := (hI.sectors m L β (by omega) hs.2.1 hs.2.2.2.1).1
      have he : MeasurableSet {ℓ | G.loopWind m L β ℓ = 0} :=
        hw (measurableSet_singleton 0)
      simpa only [F, hm, ite_false] using
        (Measurable.ite he measurable_const measurable_const :
          Measurable (fun ℓ => if G.loopWind m L β ℓ = 0 then (0 : ℝ≥0∞) else 1))
  have hcount : ∀ ω, (windingCount G N L a β ω : ℝ≥0∞) ≤
      ((G.cycles N L a β ω).map (fun c => F c.1 c.2)).sum := by
    intro ω
    apply finite_phase_count_le_test (α := Σ m : ℕ, G.Loop m L β)
      (fun c => G.loopWind c.1 L β c.2) (fun c => F c.1 c.2)
    intro c
    dsimp only [F]
    by_cases hm : c.1 = 0
    · simp only [hm, ite_true]
      split_ifs <;> norm_num
    · simp only [hm, ite_false, le_refl]
  refine (lintegral_mono hcount).trans ((hI.cycles N L a β hs F hF).trans ?_)
  apply Finset.sum_le_sum
  intro m hm
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm1
  have hZ := (hI.basic.1 N L a β hs).1
  have hratio : G.Z (N - m) L a β / (m * G.Z N L a β) ≤ fug N L a β ^ m / m := by
    apply (div_le_iff₀ (mul_pos hm0 hZ)).mpr
    calc
      G.Z (N - m) L a β ≤ fug N L a β ^ m * G.Z N L a β := hr N L a β hs hε m hmN
      _ = fug N L a β ^ m / m * (m * G.Z N L a β) := by
        field_simp
  have hsector : (∫⁻ ℓ, F m ℓ ∂(G.bridge m L β)) =
      ∑' k : Z3, if k = 0 then 0 else
        ENNReal.ofReal (L ^ 3 * heat (m * β) (L ^ 2 * zsq k)) := by
    have hmne : m ≠ 0 := by omega
    simp only [F, hmne, ite_false]
    rw [finite_phase_sector_integral _ _
      (hI.sectors m L β hm1 hs.2.1 hs.2.2.2.1).1]
    apply tsum_congr
    intro k
    split_ifs
    · rfl
    · exact (hI.sectors m L β hm1 hs.2.1 hs.2.2.2.1).2 k
  rw [hsector]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hratio) le_rfl

theorem finite_phase_fug_pos (G : TorusGas) (N : ℕ) (L a β : ℝ)
    (hs : Std G N L a β) (hε : epsEx N L a < 1) : 0 < fug N L a β := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast hs.1
  have hL := hs.2.1
  have hβ := hs.2.2.2.1
  have hd : 0 < 1 - epsEx N L a := sub_pos.mpr hε
  unfold fug rhoL lam
  positivity

theorem finite_phase_part_a (G : TorusGas) (h6 : NodeN6Statement)
    (hn : NodeNumericsStatement) (hzeta : NodeZetaStatement) (h7 : NodeN7cStatement)
    (hI : NormalImports G) (hr : LemNormalRatioConsequenceStatement G) :
    ThmNormalFinitePartAStatement G := by
  intro N L a β hs hε hz hc
  refine ⟨finite_phase_probability_le_count G hI N L a β hs, ?_⟩
  refine (finite_phase_cycle_bound G hI hr N L a β hs hε).trans ?_
  simpa only [pStar, gammaStar] using finite_phase_sum_bound h6 hn hzeta h7 N L β
    (fug N L a β) hs.2.1 hs.2.2.2.1 ⟨finite_phase_fug_pos G N L a β hs hε, hz⟩ hc

theorem finite_phase_part_b (G : TorusGas)
    (ha : ThmNormalFinitePartAStatement G) (hr : LemNormalResponseStatement G)
    (hb : PropIdWindingBoundsStatement G) : ThmNormalFinitePartBStatement G := by
  intro N L a β hs hε hz hc
  have hpa := ha N L a β hs hε hz hc
  have hp : G.μ N L a β {ω | W1 G N L a β ω ≠ 0} ≤ ENNReal.ofReal (pStar N L a β) := by
    refine (measure_mono ?_).trans (hpa.1.trans hpa.2)
    intro ω hω hw
    apply hω
    simp [W1, hw]
  have hpstar : 0 ≤ pStar N L a β := by
    have hL := hs.2.1
    have hβ := hs.2.2.2.1
    unfold pStar lam
    positivity
  have hpR : (G.μ N L a β).real {ω | W1 G N L a β ω ≠ 0} ≤ pStar N L a β := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp).trans_eq (ENNReal.toReal_ofReal hpstar)
  obtain ⟨hLp, hvar, hfs⟩ := hr N L a β hs
  refine ⟨hLp, (hb N L a β hs).1, hfs, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpR) (by norm_num)
  · refine hvar.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpR) ?_)
    have hβ := hs.2.2.2.1
    positivity

theorem node_n8 (G : TorusGas) : NodeN8Statement G := by
  intro h6 hn hzeta h7 hI hratio hresponse hbounds
  have ha := finite_phase_part_a G h6 hn hzeta h7 hI hratio
  exact ⟨ha, finite_phase_part_b G ha hresponse hbounds⟩

end SFLean.Normal
