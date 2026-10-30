module

public import SFLean.Full.NCRI.RescalingEasy
public import SFLean.Proofs.Skeleton.ContainerRescaling

@[expose] public section

/-! The container scalar ceiling choice, using the proved arithmetic donor. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

theorem scalar_rescaling : ScalarRescalingStatement := by
  intro s hα δ Dmin hδ hDmin hTmin Ω hsize K₀ hK₀ a ρ₁ ρ₂ ha hρ₁ hρ₁₂ hsmall
  have hαpos : 0 < s.alpha0 := by linarith
  let σ₁ := SFLean.Skeleton.srho s.alpha0 a ρ₁
  have hσ₁ : 0 < σ₁ := SFLean.Skeleton.container_srho_pos hαpos ha hρ₁
  have hK₀pos : (0 : ℝ) < K₀ := by exact_mod_cast (by omega : 0 < K₀)
  refine ⟨(K₀ : ℝ)*σ₁, mul_pos hK₀pos hσ₁, ?_⟩
  intro L hL N hd T hT
  let ρ := density Ω N L
  have hρ : 0 < ρ := hρ₁.trans_le hd.1
  have hN : 1 ≤ N := density_positive_particle Ω N L hsize hρ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNr' : 0 < (N : ℝ)/size Ω := div_pos hNr hsize
  let σ := SFLean.Skeleton.srho s.alpha0 a ρ
  have hσ : 0 < σ := SFLean.Skeleton.container_srho_pos hαpos ha hρ
  have hσσ : σ ≤ σ₁ := by
    unfold σ σ₁ SFLean.Skeleton.srho
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    exact div_le_div_of_nonneg_left hαpos.le (mul_pos ha hρ₁)
      (mul_le_mul_of_nonneg_left hd.1 ha.le)
  let k : ℕ := ⌈L.val/σ⌉₊
  have hkreal : (K₀ : ℝ) ≤ (k : ℝ) := by
    have hkceil : L.val/σ ≤ (k : ℝ) := Nat.le_ceil _
    have hKl : (K₀ : ℝ)*σ ≤ L.val :=
      (mul_le_mul_of_nonneg_left hσσ hK₀pos.le).trans hL
    exact ((le_div_iff₀ hσ).2 hKl).trans hkceil
  have hk : K₀ ≤ k := by exact_mod_cast hkreal
  have hkpos : 0 < k := by omega
  let K : LatticeScale := ⟨k, hkpos⟩
  let u : ℝ := L.val/(k : ℝ)
  have hkp : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hu : 0 < u := div_pos L.property hkp
  have hρeq : ((N : ℝ)/size Ω)/L.val^3 = ρ := by
    dsimp [ρ, density]
    ring
  have hsmall' : (((N : ℝ)/size Ω)/L.val^3)*a^3 ≤
      2*(s.alpha0^3/(16*Dmin^2)) := by
    rw [hρeq]
    exact ((mul_le_mul_of_nonneg_right hd.2 (pow_nonneg ha.le 3)).trans hsmall).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have hTs : T.val ≤ SFLean.Skeleton.Tstar (1/16) s.alpha0 a
      (((N : ℝ)/size Ω)/L.val^3) := by
    rw [hρeq]
    convert hT using 1
    unfold SFLean.Skeleton.Tstar temperatureStar SFLean.Skeleton.Drho referenceDensity
    ring
  have hτ : (1/16 : ℝ)*s.alpha0/Real.log Dmin ≤ 1/4 := by
    convert hTmin using 1 <;> ring
  have hk8 : 8 ≤ ⌈L.val/SFLean.Skeleton.srho s.alpha0 a (((N : ℝ)/size Ω)/L.val^3)⌉₊ := by
    rw [hρeq]
    exact hK₀.trans hk
  have hret := SFLean.Skeleton.container_return_to_units hα (by norm_num : (0 : ℝ) < 1/16)
    (by linarith : 1 < Dmin) hτ hδ ha L.property hNr' hsmall' T.property hTs hk8
  dsimp only at hret
  rw [hρeq] at hret
  change Dmin ≤ ((N : ℝ)/size Ω)/(k : ℝ)^3 ∧
    ((N : ℝ)/size Ω)/(k : ℝ)^3 ≤ SFLean.Skeleton.Drho s.alpha0 a ρ ∧
    s.alpha0/2 ≤ ρ*a*u^2 ∧ ρ*a*u^2 ≤ s.alpha0 ∧
    (u^2*T.val)*Real.log (((N : ℝ)/size Ω)/(k : ℝ)^3) ≤ (1/16 : ℝ)*s.alpha0 ∧
    δ.val < 1/(u^2*T.val) at hret
  have hDkey : ((N : ℝ)/size Ω)/(k : ℝ)^3 = density Ω N (latticeLength K) := by
    dsimp [density, latticeLength, K]
    ring
  rw [hDkey] at hret
  have hD : 0 < density Ω N (latticeLength K) := by linarith [hret.1]
  have hDtwo : 2 < density Ω N (latticeLength K) := hDmin.trans_le hret.1
  have hlog : 0 < Real.log (density Ω N (latticeLength K)) :=
    Real.log_pos (by linarith)
  have hTsc : u^2*T.val ≤ s.alpha0/(16*Real.log (density Ω N (latticeLength K))) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hlog)).2
    nlinarith [hret.2.2.2.2.1]
  have hLK : L.val = u*(K.val : ℝ) := by dsimp [u, K]; field_simp
  have hDeq : density Ω N (latticeLength K) = density Ω N L*u^3 := by
    dsimp [density, latticeLength, K, u]
    field_simp [L.property.ne', hkp.ne', hsize.ne']
  have har : rescaledAlpha Ω N L a u / density Ω N (latticeLength K) = a/u := by
    unfold rescaledAlpha
    rw [hDeq]
    have hρ' : density Ω N L ≠ 0 := hρ.ne'
    field_simp [hρ', hu.ne']
  exact ⟨K, u, hu, hk, hLK, hDeq, hret.1, hret.2.1,
    ⟨hret.2.2.1, hret.2.2.2.1.trans (by linarith)⟩, hTsc,
    by simpa only [one_div] using hret.2.2.2.2.2, har⟩

end SFLean.Full.NCRI
