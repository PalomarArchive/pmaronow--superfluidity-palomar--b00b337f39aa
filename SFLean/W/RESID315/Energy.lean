module

public import SFLean.Full.Contrib.BHYP.FeynmanKac
public import SFLean.W.WSFK02.Correlation

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.RESID315
open SFLean.Full.Operators

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι]

/-- The zero-potential energy data, without a kernel or spectral selection. -/
def EnergyFamily (D : Submodule ℂ (FormJet H ι)) (G : Submodule ℂ H) [CompleteSpace G]
    (P : ℝ → G →L[ℂ] G) : Prop :=
  P 0 = 1 ∧
  (∀ s t, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t)) ∧
  (∀ g, Continuous (fun t : ℝ => P (max 0 t) g)) ∧
  (∀ t, 0 ≤ t → IsSelfAdjoint (P t)) ∧
  (∀ t, 0 ≤ t → ∀ g, ‖P t g‖ ≤ ‖g‖) ∧
  (∀ g : G,
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖g‖^2 - (inner ℂ g (P t g)).re ≤ C*t) ↔
    ∃ u ∈ D, scalar u = (g : H)) ∧
  (∀ u ∈ D, ∀ g : G, scalar u = (g : H) →
    Tendsto (fun t : ℝ => t⁻¹ * (‖g‖^2 - (inner ℂ g (P t g)).re))
      (𝓝[>] 0) (𝓝 (kinetic u)))

theorem energy_domain_preserved (D : Submodule ℂ (FormJet H ι)) (G : Submodule ℂ H) [CompleteSpace G]
    (P : ℝ → G →L[ℂ] G) (hP : EnergyFamily D G P)
    (t : ℝ) (ht : 0 ≤ t) (g : G) (hg : ∃ u ∈ D, scalar u = (g : H)) :
    ∃ u ∈ D, scalar u = (P t g : H) := by
  obtain ⟨hz, hm, hc, hs, hn, he, hd⟩ := hP
  obtain ⟨C, hC, hCg⟩ := (he g).mpr hg
  apply (he (P t g)).mp
  refine ⟨C, hC, fun s hsp hs1 => ?_⟩
  have hcomm : Commute (P t) (1 - P s) := by
    apply (Commute.one_right _).sub_right
    change (P t).comp (P s) = (P s).comp (P t)
    rw [← hm t s ht hsp.le, ← hm s t hsp.le ht, add_comm]
  have h := WSFK02.positive_quadratic_bound (H := G) (P t) (1 - P s) 1
    (hs t ht)
    (WSFK02.one_sub_positive (H := G) (P s) (hs s hsp.le) (hn s hsp.le))
    hcomm (fun z => by simpa only [one_mul] using hn t ht z) g
  have he (x : G) : (inner ℂ x ((1 - P s) x)).re =
      ‖x‖^2 - (inner ℂ x (P s x)).re := by
    simp only [sub_apply, one_apply_eq_self,
      inner_sub_right, Complex.sub_re, WSFK02.inner_self_re]
  rw [he, he, one_pow, one_mul] at h
  exact h.trans (hCg s hsp hs1)

theorem kinetic_add (u v : FormJet H ι) :
    kinetic (u+v) - kinetic u - kinetic v = 2 * (kineticPair u v).re := by
  simp only [kinetic, kineticPair, gradient, PiLp.add_apply,
    Complex.re_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_add_sq (𝕜 := ℂ)]
  simp only [RCLike.re_eq_complex_re]
  ring

theorem mixed_energy_limit (D : Submodule ℂ (FormJet H ι)) (G : Submodule ℂ H) [CompleteSpace G]
    (P : ℝ → G →L[ℂ] G) (hP : EnergyFamily D G P)
    (u v : FormJet H ι) (hu : u ∈ D) (hv : v ∈ D)
    (x y : G) (hx : scalar u = (x : H)) (hy : scalar v = (y : H)) :
    Tendsto (fun s : ℝ => s⁻¹ * ((inner ℂ x y).re -
      (inner ℂ x (P s y)).re)) (𝓝[>] 0) (𝓝 (kineticPair u v).re) := by
  obtain ⟨hz, hm, hc, hs, hn, he, hd⟩ := hP
  have hxy : scalar (u+v) = ((x+y : G) : H) := by
    change scalar u + scalar v = (x : H) + (y : H)
    rw [hx, hy]
  have hh := (((hd (u+v) (D.add_mem hu hv) (x+y) hxy).sub
    (hd u hu x hx)).sub (hd v hv y hy)).div_const 2
  rw [kinetic_add] at hh
  convert hh.congr' ?_ using 1
  · congr 1
    ring
  · filter_upwards [self_mem_nhdsWithin] with s hsp
    have h := WSFK02.energyDefect_add (H := G) (P s) (hs s hsp.le) x y
    dsimp only [WSFK02.energyDefect] at h
    linear_combination (s⁻¹ / 2) * h

theorem weak_mixed_limit (D : Submodule ℂ (FormJet H ι)) (G : Submodule ℂ H) [CompleteSpace G]
    (P : ℝ → G →L[ℂ] G) (hP : EnergyFamily D G P)
    (u : FormJet H ι) (hu : u ∈ D) (x : G) (hx : scalar u = (x : H))
    (E : ℝ) (hweak : ∀ v ∈ D,
      kineticPair v u = (E : ℂ) * inner ℂ (scalar v) (scalar u))
    (y : G) (hy : ∃ v ∈ D, scalar v = (y : H)) :
    Tendsto (fun s : ℝ => s⁻¹ * ((inner ℂ x y).re -
      (inner ℂ x (P s y)).re)) (𝓝[>] 0) (𝓝 (E * (inner ℂ x y).re)) := by
  obtain ⟨v, hv, hy⟩ := hy
  have hreal : (kineticPair u v).re = E * (inner ℂ x y).re := by
    have hs : (kineticPair u v).re = (kineticPair v u).re := by
      simp only [kineticPair, Complex.re_sum]
      exact Finset.sum_congr rfl (fun i _ => inner_re_symm (𝕜 := ℂ) _ _)
    rw [hs, hweak v hv, hx, hy]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact congrArg (E * ·) (inner_re_symm (𝕜 := ℂ) _ _)
  simpa only [hreal] using mixed_energy_limit D G P hP u v hu hv x y hx hy

end SFLean.Full.W.RESID315
