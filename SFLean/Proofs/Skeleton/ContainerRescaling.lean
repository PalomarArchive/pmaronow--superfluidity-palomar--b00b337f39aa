module

public import SFLean.Statements.Skeleton.Nodes

@[expose] public section

noncomputable section
open Real
namespace SFLean.Skeleton

lemma container_srho_pos {α0 a ρ : ℝ} (hα : 0 < α0) (ha : 0 < a) (hρ : 0 < ρ) : 0 < srho α0 a ρ :=
  Real.rpow_pos_of_pos (div_pos hα (mul_pos ha hρ)) _

lemma container_srho_sq {α0 a ρ : ℝ} (hα : 0 < α0) (ha : 0 < a) (hρ : 0 < ρ) :
    srho α0 a ρ ^ 2 = α0 / (a * ρ) := by
  unfold srho
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hα (mul_pos ha hρ)).le]
  norm_num

/-- §10.4: `D_ρ = ρ s_ρ³`. -/
lemma container_Drho_eq {α0 a ρ : ℝ} (hα : 0 < α0) (ha : 0 < a) (hρ : 0 < ρ) :
    Drho α0 a ρ = ρ * srho α0 a ρ ^ 3 := by
  have hq : 0 < α0 / (a * ρ) := div_pos hα (mul_pos ha hρ)
  unfold Drho srho
  conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
  rw [Real.div_rpow hα.le (mul_pos ha hρ).le, Real.mul_rpow ha.le hρ.le,
    Real.mul_rpow hρ.le (pow_pos ha 3).le]
  have h1 : (a ^ 3 : ℝ) ^ (-(1 / 2) : ℝ) = a ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  have h2 : ρ ^ (-(1 / 2) : ℝ) = ρ * ρ ^ (-(3 / 2) : ℝ) := by
    rw [show (-(1 / 2) : ℝ) = 1 + (-(3 / 2)) by norm_num, Real.rpow_add hρ, Real.rpow_one]
  have h3 : a ^ (-(3 / 2) : ℝ) = (a ^ ((1 : ℝ) / 2 * 3))⁻¹ := by
    rw [Real.rpow_neg ha.le]; norm_num
  have h4 : ρ ^ (-(3 / 2) : ℝ) = (ρ ^ ((1 : ℝ) / 2 * 3))⁻¹ := by
    rw [Real.rpow_neg hρ.le]; norm_num
  rw [h1, h2, h3, h4]
  field_simp
  norm_num
  ring

/-- §10.4: `T_*(a,ρ) = τ₀ / (s_ρ² log D_ρ)` with `τ₀ = κ_T α₀`. -/
lemma container_Tstar_eq {κT α0 a ρ : ℝ} (hα : 0 < α0) (ha : 0 < a) (hρ : 0 < ρ) :
    Tstar κT α0 a ρ = κT * α0 / (srho α0 a ρ ^ 2 * Real.log (Drho α0 a ρ)) := by
  unfold Tstar
  rw [container_srho_sq hα ha hρ]
  rcases eq_or_ne (Real.log (Drho α0 a ρ)) 0 with h | h
  · simp [h]
  · field_simp

/-- The step `(7/8)³ √8 ≥ 1` of §10.4 (written with `√8 = 8^{1/2}`). -/
lemma container_seven_eighths_cube_sqrt8 : (1 : ℝ) ≤ (7 / 8) ^ 3 * Real.sqrt 8 := by
  have h : (2.8 : ℝ) ≤ Real.sqrt 8 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  nlinarith

/-- The bullet list of the proof of Thm 1.1 (§10.4), in the form used there.
Inputs: the constants `α₀ ≥ 2`, `D_min > 1`, `τ₀ = κ_T α₀` with `τ₀ / log D_min ≤ 1/4`, the slab
time `δ ≤ 2`, a physical state `(N, L, a, T)` with `ρ_L a³ ≤ 2 c₀ = α₀³/(8 D_min²)`, `0 < T ≤ T_*(a,ρ_L)`,
and `K = ⌈L/s_{ρ_L}⌉ ≥ 8`. -/
theorem container_return_to_units
    {α0 κT Dmin δ a L T : ℝ} {N : ℝ}
    (hα0 : 2 ≤ α0) (_hκ : 0 < κT) (hDmin : 1 < Dmin)
    (hτ : κT * α0 / Real.log Dmin ≤ 1 / 4) (hδ : δ ≤ 2)
    (ha : 0 < a) (hL : 0 < L) (hN : 0 < N)
    (hc0 : (N / L ^ 3) * a ^ 3 ≤ 2 * (α0 ^ 3 / (16 * Dmin ^ 2)))
    (hT : 0 < T) (hTs : T ≤ Tstar κT α0 a (N / L ^ 3))
    (hK : 8 ≤ ⌈L / srho α0 a (N / L ^ 3)⌉₊) :
    let ρL : ℝ := N / L ^ 3
    let K : ℝ := ⌈L / srho α0 a ρL⌉₊
    let s : ℝ := L / K
    let D : ℝ := N / K ^ 3
    let α : ℝ := ρL * a * s ^ 2
    let TK : ℝ := s ^ 2 * T
    Dmin ≤ D ∧ D ≤ Drho α0 a ρL ∧ α0 / 2 ≤ α ∧ α ≤ α0 ∧ TK * Real.log D ≤ κT * α0 ∧
      δ < 1 / TK := by
  intro ρL K s D α TK
  have hK8 : (8 : ℝ) ≤ K := by
    show (8 : ℝ) ≤ ((⌈L / srho α0 a (N / L ^ 3)⌉₊ : ℕ) : ℝ); exact_mod_cast hK
  have hα0pos : 0 < α0 := by linarith
  have hρ : 0 < ρL := div_pos (by exact_mod_cast hN) (pow_pos hL 3)
  set s0 := srho α0 a ρL with hs0def
  have hs0 : 0 < s0 := container_srho_pos hα0pos ha hρ
  have hKpos : 0 < K := by linarith
  -- K - 1 < L/s0 ≤ K
  have hceil1 : L / s0 ≤ K := Nat.le_ceil _
  have hceil2 : K < L / s0 + 1 := Nat.ceil_lt_add_one (div_pos hL hs0).le
  have hs_le : s ≤ s0 := by
    rw [div_le_iff₀ hKpos]; rw [div_le_iff₀ hs0] at hceil1; linarith [mul_comm s0 K]
  have hs_ge : (7 / 8) * s0 ≤ s := by
    have : (K - 1) * s0 < L := by
      have := (lt_div_iff₀ hs0).1 (by linarith : K - 1 < L / s0); linarith
    rw [le_div_iff₀ hKpos]
    nlinarith
  have hs_pos : 0 < s := div_pos hL hKpos
  have hDeq : D = ρL * s ^ 3 := by
    simp only [D, ρL, s]; field_simp
  have hDrho : Drho α0 a ρL = ρL * s0 ^ 3 := container_Drho_eq hα0pos ha hρ
  have hs0sq : s0 ^ 2 = α0 / (a * ρL) := container_srho_sq hα0pos ha hρ
  -- D_ρ ≥ √8 D_min from ρ_L a³ ≤ α₀³/(8 D_min²)
  have hDrho_ge : Real.sqrt 8 * Dmin ≤ Drho α0 a ρL := by
    have hq : 0 < ρL * a ^ 3 := mul_pos hρ (pow_pos ha 3)
    have key : (Real.sqrt 8 * Dmin) ^ 2 ≤ (Drho α0 a ρL) ^ 2 := by
      have e1 : (Drho α0 a ρL) ^ 2 = α0 ^ 3 / (ρL * a ^ 3) := by
        unfold Drho
        rw [mul_pow, ← Real.rpow_natCast (α0 ^ (3 / 2 : ℝ)), ← Real.rpow_mul hα0pos.le,
          ← Real.rpow_natCast ((ρL * a ^ 3) ^ (-(1 / 2) : ℝ)), ← Real.rpow_mul hq.le]
        norm_num
        rw [Real.rpow_neg_one, ← Real.rpow_natCast]; norm_num; ring
      rw [e1, mul_pow, Real.sq_sqrt (by norm_num), le_div_iff₀ hq]
      have : ρL * a ^ 3 ≤ α0 ^ 3 / (8 * Dmin ^ 2) := by
        have := hc0; simp only [ρL] at this ⊢; linarith [show 2 * (α0 ^ 3 / (16 * Dmin ^ 2)) =
          α0 ^ 3 / (8 * Dmin ^ 2) by ring]
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    have hDpos : 0 ≤ Drho α0 a ρL := by unfold Drho; positivity
    exact (pow_le_pow_iff_left₀ (by positivity) hDpos two_ne_zero).1 key
  -- the bullets
  have hs3 : (7 / 8 : ℝ) ^ 3 * s0 ^ 3 ≤ s ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hs_ge 3
  have hD_le : D ≤ Drho α0 a ρL := by
    rw [hDeq, hDrho]; gcongr
  have hD_ge : Dmin ≤ D := by
    have h1 : (7 / 8 : ℝ) ^ 3 * Drho α0 a ρL ≤ D := by
      rw [hDeq, hDrho]; nlinarith [hρ.le]
    have h2 : Dmin ≤ (7 / 8 : ℝ) ^ 3 * (Real.sqrt 8 * Dmin) := by
      nlinarith [container_seven_eighths_cube_sqrt8]
    nlinarith
  have hαeq : ρL * a * s0 ^ 2 = α0 := by
    rw [hs0sq]; field_simp
  have hα_le : α ≤ α0 := by
    rw [← hαeq]; simp only [α]; gcongr
  have hα_ge : α0 / 2 ≤ α := by
    have : (7 / 8 : ℝ) ^ 2 * s0 ^ 2 ≤ s ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hs_ge 2
    have h' : (7 / 8 : ℝ) ^ 2 * α0 ≤ α := by
      rw [← hαeq]; simp only [α]
      have : 0 ≤ ρL * a := by positivity
      nlinarith
    nlinarith
  have hD1 : 1 < D := lt_of_lt_of_le hDmin hD_ge
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hlogDrho : Real.log D ≤ Real.log (Drho α0 a ρL) := Real.log_le_log (by linarith) hD_le
  have hTK : TK * Real.log D ≤ κT * α0 := by
    have hT' := hTs
    rw [container_Tstar_eq hα0pos ha hρ] at hT'
    have hlogpos : 0 < Real.log (Drho α0 a ρL) := lt_of_lt_of_le hlogD hlogDrho
    rw [le_div_iff₀ (by positivity)] at hT'
    have hs2 : s ^ 2 ≤ s0 ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le 2
    calc TK * Real.log D = s ^ 2 * T * Real.log D := rfl
      _ ≤ s0 ^ 2 * T * Real.log (Drho α0 a ρL) := by gcongr
      _ = T * (s0 ^ 2 * Real.log (Drho α0 a ρL)) := by ring
      _ ≤ κT * α0 := hT'
  have hTKpos : 0 < TK := by positivity
  have hβ : 4 ≤ 1 / TK := by
    have hlogDmin : 0 < Real.log Dmin := Real.log_pos hDmin
    rw [div_le_iff₀ hlogDmin] at hτ
    rw [le_div_iff₀ hTKpos]
    have : Real.log Dmin ≤ Real.log D := Real.log_le_log (by linarith) hD_ge
    have hquarter : TK ≤ 1 / 4 := (mul_le_mul_iff_left₀ hlogDmin).1 (calc
      TK * Real.log Dmin ≤ TK * Real.log D := mul_le_mul_of_nonneg_left this hTKpos.le
      _ ≤ κT * α0 := hTK
      _ ≤ (1 / 4) * Real.log Dmin := hτ)
    linarith only [hquarter]
  exact ⟨hD_ge, hD_le, hα_ge, hα_le, hTK, by linarith⟩


/-- The container rescaling node, against its node interface. -/
theorem node_container_rescaling : NodeContainerRescalingStatement := @container_return_to_units

end SFLean.Skeleton
