module

public import SFLean.W.CFIX02.EnergyPolarization

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.CFIX02

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem contraction_energy_nonneg (P : ℝ → H →L[ℂ] H)
    (hn : ∀ t, 0 ≤ t → ∀ f, ‖P t f‖ ≤ ‖f‖) (f : H) (q : ℝ)
    (hd : Tendsto (fun t : ℝ => t⁻¹ * quadraticDefect (P t) f)
      (𝓝[>] 0) (𝓝 q)) : 0 ≤ q := by
  apply ge_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply mul_nonneg (inv_nonneg.mpr (le_of_lt ht))
  apply sub_nonneg.mpr
  exact (re_inner_le_norm (𝕜 := ℂ) f (P t f)).trans
    ((mul_le_mul_of_nonneg_left (hn t (le_of_lt ht) f) (norm_nonneg f)).trans_eq (by ring))

theorem laplace_energy_bound (P : ℝ → H →L[ℂ] H)
    (ha : ∀ s t, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t))
    (hc : ∀ f, Continuous (fun t : ℝ => P (max 0 t) f))
    (hn : ∀ t, 0 ≤ t → ∀ f, ‖P t f‖ ≤ ‖f‖) (f : H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      quadraticDefect (P t) (OAI.HardSphere.semigroupLaplace P f) ≤ C*t := by
  let L := OAI.HardSphere.semigroupLaplace P f
  refine ⟨(2 * Real.exp 1) * ‖f‖^2, by positivity, ?_⟩
  intro t ht ht1
  have hi := re_inner_le_norm (𝕜 := ℂ) L (L - P t L)
  have hs : (inner ℂ L L).re = ‖L‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) L).symm
  rw [RCLike.re_to_complex, inner_sub_right, Complex.sub_re, hs] at hi
  have hL := OAI.HardSphere.semigroupLaplace_norm_le P hc hn f
  have hD := OAI.HardSphere.semigroupLaplace_norm_sub_le P ha hc hn f ht.le ht1
  exact hi.trans ((mul_le_mul hL hD (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))

end Hilbert

section Form
variable {J H : Type*} [AddCommGroup J] [Module ℂ J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (s : J →ₗ[ℂ] H) (b : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (q : J → ℝ)
  (hb : ∀ u v, b u v = star (b v u)) (hq : ∀ u, b u u = (q u : ℂ))

include hq

theorem weak_resolvent_unique (hn : ∀ u, 0 ≤ q u) (u w : J) (f : H)
    (hu : ∀ v, b v u + inner ℂ (s v) (s u) = inner ℂ (s v) f)
    (hw : ∀ v, b v w + inner ℂ (s v) (s w) = inner ℂ (s v) f) : s u = s w := by
  have he : b (u-w) (u-w) + inner ℂ (s (u-w)) (s (u-w)) = 0 := by
    have h := (hu (u-w)).trans (hw (u-w)).symm
    rw [(b (u-w)).map_sub]
    simp only [s.map_sub, inner_sub_right] at h ⊢
    linear_combination h
  rw [hq, inner_self_eq_norm_sq_to_K] at he
  have hr : q (u-w) + ‖s (u-w)‖^2 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    exact he
  have hz : s (u-w) = 0 := norm_eq_zero.mp (by nlinarith [hn (u-w), norm_nonneg (s (u-w))])
  simpa only [map_sub, sub_eq_zero] using hz

include hb

theorem contraction_form_eigenvector (P : ℝ → H →L[ℂ] H)
    (hz : P 0 = 1)
    (ha : ∀ s t, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t))
    (hc : ∀ f, Continuous (fun t : ℝ => P (max 0 t) f))
    (hsa : ∀ t, 0 ≤ t → IsSelfAdjoint (P t))
    (hn : ∀ t, 0 ≤ t → ∀ f, ‖P t f‖ ≤ ‖f‖)
    (hdom : ∀ g : H,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → quadraticDefect (P t) g ≤ C*t) →
      ∃ u : J, s u = g)
    (hd : ∀ u : J, Tendsto (fun t : ℝ => t⁻¹ * quadraticDefect (P t) (s u))
      (𝓝[>] 0) (𝓝 (q u)))
    (e : J) (a : ℝ) (he : ∀ v, b v e = (a : ℂ) * inner ℂ (s v) (s e))
    (he1 : ‖s e‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    P t (s e) = (Real.exp (-t*a) : ℂ) • s e := by
  have hpos (u : J) : 0 ≤ q u := contraction_energy_nonneg P hn (s u) (q u) (hd u)
  have hapos : 0 ≤ a := by
    have h := (hq e).symm.trans (he e)
    rw [inner_self_eq_norm_sq_to_K, he1] at h
    have hr : q e = a := by
      apply Complex.ofReal_injective
      change (q e : ℂ) = (a : ℂ) * (1 : ℂ)^2 at h
      simpa only [one_pow, mul_one] using h
    exact hr ▸ hpos e
  let L := OAI.HardSphere.semigroupLaplace P (s e)
  obtain ⟨u, hu⟩ := hdom L (laplace_energy_bound P ha hc hn (s e))
  have hstrong : Tendsto (fun t : ℝ => (t⁻¹ : ℂ) • (s u - P t (s u)))
      (𝓝[>] 0) (𝓝 (s e - s u)) := by
    simpa only [hu, hz, one_apply_eq_self] using
      OAI.HardSphere.semigroupLaplace_difference_tendsto_complex P ha hc hn (s e)
  have hweak (v : J) : b v u + inner ℂ (s v) (s u) = inner ℂ (s v) (s e) := by
    have h := form_pairing_of_strong_limit s b q hb hq P (fun t ht => hsa t ht.le)
      hd u (s e - s u) hstrong v
    rw [inner_sub_right] at h
    linear_combination h
  let r : ℝ := (1+a)⁻¹
  have hr : 0 < r := inv_pos.mpr (by linarith)
  have hrc : (r : ℂ) * ((a : ℂ) + 1) = 1 := by
    dsimp only [r]
    push_cast
    rw [add_comm (a : ℂ) 1, inv_mul_cancel₀]
    exact_mod_cast (ne_of_gt (show 0 < 1+a by linarith))
  have hcandidate (v : J) :
      b v ((r : ℂ) • e) + inner ℂ (s v) (s ((r : ℂ) • e)) = inner ℂ (s v) (s e) := by
    rw [(b v).map_smul, s.map_smul, inner_smul_right, he]
    change (r : ℂ) * ((a : ℂ) * inner ℂ (s v) (s e)) +
      (r : ℂ) * inner ℂ (s v) (s e) = _
    linear_combination hrc * inner ℂ (s v) (s e)
  have heq := weak_resolvent_unique s b q hq hpos u ((r : ℂ) • e) (s e) hweak hcandidate
  have hL : L = r • s e := by
    rw [hu, s.map_smul] at heq
    exact heq.trans (IsScalarTower.algebraMap_smul ℂ r (s e))
  have h := OAI.HardSphere.semigroupLaplace_eigenvector P ha hc hn (s e) hr hL ht
  have hex : (1-r⁻¹)*t = -t*a := by dsimp only [r]; rw [inv_inv]; ring
  rw [hex] at h
  exact h.trans (IsScalarTower.algebraMap_smul ℂ _ _).symm

end Form

end SFLean.Full.W.CFIX02
