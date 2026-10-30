module

public import SFLean.Statements.Skeleton.Nodes
public import SFLean.Proofs.Skeleton.Q6a_Rotation

@[expose] public section

noncomputable section
open Real
namespace SFLean.Skeleton

lemma q6a_scaled_normalization {c D u T L K ρ : ℝ}
    (hu : 0 < u) (hT : 0 < T) (hD : 0 < D)
    (hDs : D = ρ * u ^ 3) (hLs : L = u * K) :
    u ^ 4 * (c * D ^ (1 / 4 : ℝ) * (1 / (u ^ 2 * T)) * K ^ 5) =
      c * D ^ (-(3 / 4) : ℝ) * ((1 / T) * ρ * L ^ 5) := by
  have hp : D ^ (1 / 4 : ℝ) = D * D ^ (-(3 / 4) : ℝ) := by
    calc D ^ (1 / 4 : ℝ) = D ^ (1 + (-(3 / 4) : ℝ)) := by congr 1; norm_num
      _ = D ^ (1 : ℝ) * D ^ (-(3 / 4) : ℝ) := Real.rpow_add hD _ _
      _ = D * D ^ (-(3 / 4) : ℝ) := by rw [Real.rpow_one]
  rw [hp, hDs, hLs]
  field_simp

lemma q6a_physical_power (hFinal : NodeFinalPowerStatement)
    {α a ρ D c : ℝ} (hα : 0 < α) (ha : 0 < a) (hρ : 0 < ρ)
    (hD : 0 < D) (hDD : D ≤ Drho α a ρ) (hc : 0 ≤ c) :
    c / α ^ (9 / 8 : ℝ) * (ρ * a ^ 3) ^ (3 / 8 : ℝ) ≤
      c * D ^ (-(3 / 4) : ℝ) := by
  have hh := hFinal hα ha hρ hD hDD (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1)
  have hp : 0 < α ^ (9 / 8 : ℝ) := Real.rpow_pos_of_pos hα _
  have hpow : (ρ * a ^ 3) ^ (3 / 8 : ℝ) / α ^ (9 / 8 : ℝ) ≤
      D ^ (-(3 / 4) : ℝ) := by
    have h16 := mul_le_mul_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 16)
    convert h16 using 1 <;> field_simp
  convert mul_le_mul_of_nonneg_left hpow hc using 1 <;> ring

lemma q6a_point_of_directional (W : World) (hI : SkeletonImports W)
    (Ω : Container) (hΩ : Ω.Valid) (N : ℕ) (L a T c : ℝ)
    (hN : 0 < N) (hL : 0 < L) (ha : 0 < a) (hT : 0 < T) (hc : 0 ≤ c)
    (hcfg : W.cfg (.box Ω) N L a)
    (hdir : ∀ n : R3, ‖n‖ = 1 →
      c * (density (.box Ω) N L * a ^ 3) ^ (3 / 8 : ℝ) *
        ((1 / T) * density (.box Ω) N L * L ^ 5) ≤
        (W.bose (.box Ω) N L a T).variance .area
          (W.bose (.box Ω) N L a T).μ n) :
    NcriPointHolds W Ω N L a T c := by
  have hsize : 0 < Ω.size := hΩ.2.2.2.1
  have hρ : 0 < density (.box Ω) N L := by
    exact div_pos (Nat.cast_pos.mpr hN) (mul_pos (pow_pos hL 3) hsize)
  have hden : 0 < (1 / T) * density (.box Ω) N L * L ^ 5 := by positivity
  have hne : {v : ℝ | ∃ n : R3, ‖n‖ = 1 ∧
      v = (W.bose (.box Ω) N L a T).variance .area
        (W.bose (.box Ω) N L a T).μ n}.Nonempty :=
    ⟨_, e3, q6a_norm_e3, rfl⟩
  have hmin : c * (density (.box Ω) N L * a ^ 3) ^ (3 / 8 : ℝ) *
      ((1 / T) * density (.box Ω) N L * L ^ 5) ≤
      (W.bose (.box Ω) N L a T).lambdaMin := by
    apply le_csInf hne
    rintro v ⟨n, hn, rfl⟩
    exact hdir n hn
  refine ⟨hcfg, (le_div_iff₀ hden).2 hmin, ?_⟩
  intro n x0 hn
  obtain ⟨hcl, hclupper⟩ := hI.classicalInertia Ω hΩ N L a T hN hL ha hT hcfg n x0 hn
  refine ⟨hcl, ?_⟩
  have hR : 0 < Ω.radius x0 := (hΩ.2.2.2.2.2.2.1 x0).1
  have hb : 0 ≤ 2 * c / (Ω.size * Ω.radius x0 ^ 2) *
      (density (.box Ω) N L * a ^ 3) ^ (3 / 8 : ℝ) := by positivity
  have heq : (2 * c / (Ω.size * Ω.radius x0 ^ 2) *
      (density (.box Ω) N L * a ^ 3) ^ (3 / 8 : ℝ)) *
      ((N : ℝ) * L ^ 2 * Ω.radius x0 ^ 2 / 2) =
      T * (c * (density (.box Ω) N L * a ^ 3) ^ (3 / 8 : ℝ) *
        ((1 / T) * density (.box Ω) N L * L ^ 5)) := by
    unfold density Domain.unitSize
    field_simp
  have hbound := (mul_le_mul_of_nonneg_left hclupper hb).trans
    (heq.le.trans (mul_le_mul_of_nonneg_left (hdir n hn) hT.le))
  have hid := (hI.rotationIdentity Ω hΩ N L a T hN hL ha hT hcfg n x0 hn).1
  unfold ncriFraction
  rw [show 1 - (W.bose (.box Ω) N L a T).inertia n x0 /
      (W.bose (.box Ω) N L a T).classicalInertia n x0 =
      ((W.bose (.box Ω) N L a T).classicalInertia n x0 -
        (W.bose (.box Ω) N L a T).inertia n x0) /
          (W.bose (.box Ω) N L a T).classicalInertia n x0 by
      field_simp, hid]
  exact (le_div_iff₀ hcl).2 hbound

end SFLean.Skeleton
