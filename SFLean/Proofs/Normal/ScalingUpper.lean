module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

/-!
Corollary 1.4, upper assertions, manuscript edaf382, §10.6.
The density majorant controls every index, including the initial finite segment.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SFLean.Normal
namespace ScalingUpper

lemma sqNorm_smul (s : ℝ) (t : R3) : sqNorm (s • t) = s ^ 2 * sqNorm t := by
  simp only [sqNorm, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma rdot_scaled (s : ℝ) (t : R3) (w : Z3) :
    rdot t (s • realWind w) = dot (s • t) w := by
  unfold rdot dot realWind
  simp only [PiLp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma measurable_dot {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Z3}
    (hW : Measurable W) (t : R3) : Measurable (fun ω => dot t (W ω)) := by
  unfold dot
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_of_countable (f := fun n : ℤ => (n : ℝ))).comp
      ((measurable_pi_apply i).comp hW)).const_mul (t i)

lemma norm_rpow_le (x : R3) {p : ℝ} (hp : 1 ≤ p) :
    ‖x‖ ^ p ≤ (3 : ℝ) ^ (p - 1) * ∑ i : Fin 3, |x i| ^ p := by
  have hn : ‖x‖ ≤ ∑ i : Fin 3, |x i| := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs]
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith [sq_abs (x 0), sq_abs (x 1), sq_abs (x 2),
        mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
        mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)),
        mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]
  exact (Real.rpow_le_rpow (norm_nonneg x) hn (by linarith)).trans
    (by
      simpa using (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
        (s := Finset.univ) hp (fun i _ => abs_nonneg (x i))))

lemma scaled_mgf (G : TorusGas) (hMGF : Thm310MGFStatement G)
    {N : ℕ} {L a β ρ : ℝ} (hstd : Std G N L a β) (hρ : 0 < ρ) (t : R3) :
    Integrable (fun ω => Real.exp (rdot t (scaledWind G N L a β ρ ω))) (G.μ N L a β) ∧
    ∫⁻ ω, ENNReal.ofReal (Real.exp (rdot t (scaledWind G N L a β ρ ω)))
      ∂(G.μ N L a β) ≤
      ENNReal.ofReal (Real.exp ((N : ℝ) * sqNorm t / (ρ * L ^ 3))) := by
  have hL := hstd.2.1
  have hβ := hstd.2.2.2.1
  have hq : 0 < β * ρ * L := by positivity
  have hs : Real.sqrt (β * ρ * L) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hq)
  have hsq := Real.sq_sqrt hq.le
  have heq : β * N * sqNorm ((Real.sqrt (β * ρ * L))⁻¹ • t) / L ^ 2 =
      (N : ℝ) * sqNorm t / (ρ * L ^ 3) := by
    rw [sqNorm_smul, inv_pow]
    rw [hsq]
    field_simp
  have hb := (hMGF N L a β hstd).2 ((Real.sqrt (β * ρ * L))⁻¹ • t)
  simp only [scaledWind, rdot_scaled, heq] at hb ⊢
  refine ⟨⟨(measurable_dot (hMGF N L a β hstd).1 _).exp.aestronglyMeasurable, ?_⟩, hb⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun ω => (Real.exp_pos _).le))]
  exact hb.trans_lt ENNReal.ofReal_lt_top

lemma scaled_coordinate_moment (G : TorusGas) (hMom : CorIdTailMomentsStatement G)
    {N : ℕ} {L a β ρ d p : ℝ} (hstd : Std G N L a β) (hρ : 0 < ρ)
    (_hd : 0 < d) (hdens : rhoL N L ≤ d * ρ) (hp : 0 < p) (i : Fin 3) :
    Integrable (fun ω => |scaledWind G N L a β ρ ω i| ^ p) (G.μ N L a β) ∧
    ∫⁻ ω, ENNReal.ofReal (|scaledWind G N L a β ρ ω i| ^ p) ∂(G.μ N L a β) ≤
      ENNReal.ofReal (p * (4 * d) ^ (p / 2) * Real.Gamma (p / 2)) := by
  classical
  have hL := hstd.2.1
  have hβ := hstd.2.2.2.1
  have hq : 0 < β * ρ * L := by positivity
  let s : ℝ := (Real.sqrt (β * ρ * L))⁻¹
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsig : 0 ≤ 2 * sigmaSq N L β := by unfold sigmaSq; positivity
  have hu : sqNorm (PiLp.single 2 i (1 : ℝ)) = 1 := by
    simp [sqNorm, PiLp.single_apply]
  have hm := ((hMom N L a β hstd (PiLp.single 2 i 1) hu).2.1 p hp)
  simp only [dot, PiLp.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hm
  have heq (ω : G.Ω) : |scaledWind G N L a β ρ ω i| ^ p =
      s ^ p * |(G.W N L a β ω i : ℝ)| ^ p := by
    change |s * (G.W N L a β ω i : ℝ)| ^ p = _
    rw [abs_mul, abs_of_nonneg hs, Real.mul_rpow hs (abs_nonneg _)]
  have hbase : s ^ 2 * (2 * sigmaSq N L β) = 4 * rhoL N L / ρ := by
    dsimp [s, sigmaSq, rhoL]
    rw [inv_pow, Real.sq_sqrt hq.le]
    field_simp
    ring
  have hpower : s ^ p * (2 * sigmaSq N L β) ^ (p / 2) =
      (4 * rhoL N L / ρ) ^ (p / 2) := by
    have hsp : s ^ p = (s ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hs]
      congr 1
      ring
    rw [hsp, ← Real.mul_rpow (sq_nonneg s) hsig, hbase]
  have hbound : 4 * rhoL N L / ρ ≤ 4 * d := by
    apply (div_le_iff₀ hρ).2
    nlinarith
  have hΓ : 0 ≤ Real.Gamma (p / 2) := (Real.Gamma_pos_of_pos (by positivity)).le
  refine ⟨(hm.1.const_mul (s ^ p)).congr (ae_of_all _ (fun ω => (heq ω).symm)), ?_⟩
  calc
    ∫⁻ ω, ENNReal.ofReal (|scaledWind G N L a β ρ ω i| ^ p) ∂(G.μ N L a β)
        = ENNReal.ofReal (s ^ p) *
          ∫⁻ ω, ENNReal.ofReal (|(G.W N L a β ω i : ℝ)| ^ p) ∂(G.μ N L a β) := by
            simp_rw [heq, ENNReal.ofReal_mul (Real.rpow_nonneg hs _)]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (s ^ p) *
        ENNReal.ofReal (p * (2 * sigmaSq N L β) ^ (p / 2) * Real.Gamma (p / 2)) :=
      mul_le_mul' le_rfl hm.2
    _ = ENNReal.ofReal (p * (4 * rhoL N L / ρ) ^ (p / 2) * Real.Gamma (p / 2)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs _)]
      congr 1
      calc
        s ^ p * (p * (2 * sigmaSq N L β) ^ (p / 2) * Real.Gamma (p / 2)) =
            p * (s ^ p * (2 * sigmaSq N L β) ^ (p / 2)) * Real.Gamma (p / 2) := by ring
        _ = _ := by rw [hpower]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by unfold rhoL; positivity)
        hbound (by positivity)) hp.le) hΓ)

lemma norm_moment_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → R3) {p b : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b)
    (hi : ∀ i, Integrable (fun ω => |X ω i| ^ p) μ)
    (hm : ∀ i, ∫⁻ ω, ENNReal.ofReal (|X ω i| ^ p) ∂μ ≤ ENNReal.ofReal b) :
    ∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ p) ∂μ ≤ ENNReal.ofReal ((3 : ℝ) ^ p * b) := by
  have hc : 0 ≤ (3 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
  calc
    ∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ p) ∂μ ≤
        ∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) *
          ∑ i : Fin 3, ENNReal.ofReal (|X ω i| ^ p) ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
          (f := fun i : Fin 3 => |X ω i| ^ p) (fun i _ => Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_mul hc]
      exact ENNReal.ofReal_le_ofReal (norm_rpow_le _ hp)
    _ = ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) *
        ∑ i : Fin 3, ∫⁻ ω, ENNReal.ofReal (|X ω i| ^ p) ∂μ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum' _ (fun i _ => (hi i).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) * ∑ _i : Fin 3, ENNReal.ofReal b := by
      exact mul_le_mul' le_rfl (Finset.sum_le_sum (fun i _ => hm i))
    _ = ENNReal.ofReal ((3 : ℝ) ^ p * b) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hb), ← ENNReal.ofReal_mul hc]
      congr 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
      ring

end ScalingUpper

/-- The explicit norm-moment estimate in the proof of Corollary 1.4. -/
theorem winding_scaling_moment_bound (G : TorusGas) (hMom : CorIdTailMomentsStatement G) :
    WindingScalingMomentBoundStatement G := by
  intro a ρ T _ha hρ _hT N L hstd d hd hdens p hp k
  have hp0 : 0 < p := by linarith
  have hΓ : 0 ≤ Real.Gamma (p / 2) := (Real.Gamma_pos_of_pos (by positivity)).le
  have hb : 0 ≤ p * (4 * d) ^ (p / 2) * Real.Gamma (p / 2) := by positivity
  have hc := ScalingUpper.scaled_coordinate_moment G hMom (hstd k) hρ hd (hdens k) hp0
  simpa only [mul_assoc] using ScalingUpper.norm_moment_le (G.μ (N k) (L k) a T⁻¹)
    (scaledWind G (N k) (L k) a T⁻¹ ρ) hp hb (fun i => (hc i).1) (fun i => (hc i).2)

/-- Node N13a: scaled MGF, the printed moment constant, and uniform sequence moments. -/
theorem node_n13_upper (G : TorusGas) : NodeN13UpperStatement G := by
  intro _hBasic hMGF hMom
  have hm := winding_scaling_moment_bound G hMom
  refine ⟨hm, ?_⟩
  intro a ρ T ha hρ hT N L hstd hconv
  constructor
  · intro k t
    exact ScalingUpper.scaled_mgf G hMGF (hstd k) hρ t
  · obtain ⟨M, hM⟩ := hconv.bddAbove_range
    let d : ℝ := max M 1 / ρ
    have hd : 0 < d := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hρ
    have hdens : ∀ k, rhoL (N k) (L k) ≤ d * ρ := by
      intro k
      dsimp [d]
      rw [div_mul_cancel₀ _ hρ.ne']
      exact (hM (mem_range_self k)).trans (le_max_left M 1)
    intro p hp
    have hΓ : 0 ≤ Real.Gamma (p / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
    refine ⟨(3 : ℝ) ^ p * p * (4 * d) ^ (p / 2) * Real.Gamma (p / 2), ?_, ?_⟩
    · have hp0 : 0 ≤ p := by linarith
      positivity
    · exact hm a ρ T ha hρ hT N L hstd d hd hdens p hp

end SFLean.Normal
