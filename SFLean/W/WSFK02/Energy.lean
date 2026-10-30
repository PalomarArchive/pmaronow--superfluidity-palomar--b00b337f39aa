module

public import SFLean.W.WSFK02.Domain
public import SFLean.W.SDX036.Spectral
public import SFLean.W.SDX016.Stability
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-! Real polarization of the quadratic energy limit against spectral basis vectors. -/

noncomputable section
set_option autoImplicit false
open Set Filter ContinuousLinearMap
open scoped Topology

namespace SFLean.Full.W.WSFK02
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.WSFK

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem inner_re_swap (f g : H) : (inner ℂ f g).re = (inner ℂ g f).re :=
  inner_re_symm (𝕜 := ℂ) _ _

theorem formPair_add_left (K : Hamiltonian H I) (f g v : H)
    (hf : f ∈ formDomain K) (hg : g ∈ formDomain K) (hv : v ∈ formDomain K) :
    formPair K (f + g) v = formPair K f v + formPair K g v := by
  simpa only [formPair, inner_add_right, star_add, mul_add, add_mul] using
    (SDX016.formPair_summable K f v hf hv).tsum_add
      (SDX016.formPair_summable K g v hg hv)

theorem formPair_add_right (K : Hamiltonian H I) (f g v : H)
    (hf : f ∈ formDomain K) (hg : g ∈ formDomain K) (hv : v ∈ formDomain K) :
    formPair K v (f + g) = formPair K v f + formPair K v g := by
  simpa only [formPair, inner_add_right, star_add, mul_add, add_mul] using
    (SDX016.formPair_summable K v f hv hf).tsum_add
      (SDX016.formPair_summable K v g hv hg)

theorem basis_formValue_add (K : Hamiltonian H I) (i : I) (g : H)
    (hg : g ∈ formDomain K) :
    formValue K (K.basis i + g) - formValue K (K.basis i) - formValue K g =
      2 * K.energy i * (inner ℂ (K.basis i) g).re := by
  have he := SDX036.basis_mem_formDomain K i
  have heg := SDX021.formDomain_add K he hg
  unfold formValue
  rw [formPair_add_left K _ _ _ he hg heg,
    formPair_add_right K _ _ _ he hg he,
    formPair_add_right K _ _ _ he hg hg,
    SDX036.formPair_basis_left, SDX036.formPair_basis_right]
  simp only [SDX036.formPair_basis_left,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, inner_re_swap g (K.basis i)]
  ring

def energyDefect (A : H →L[ℂ] H) (g : H) : ℝ :=
  ‖g‖^2 - (inner ℂ g (A g)).re

theorem energyDefect_add (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (f g : H) :
    energyDefect A (f + g) - energyDefect A f - energyDefect A g =
      2 * ((inner ℂ f g).re - (inner ℂ f (A g)).re) := by
  have hs : inner ℂ (A f) g = inner ℂ f (A g) :=
    isSelfAdjoint_iff_isSymmetric.mp hA f g
  have hr : (inner ℂ g (A f)).re = (inner ℂ f (A g)).re := by
    rw [inner_re_swap, hs]
  have hn : ‖f + g‖^2 = ‖f‖^2 + 2 * (inner ℂ f g).re + ‖g‖^2 :=
    norm_add_sq (𝕜 := ℂ) f g
  simp only [energyDefect, map_add, inner_add_left, inner_add_right, Complex.add_re, hr, hn]
  ring

theorem basis_mixed_energy_limit (K : Hamiltonian H I)
    (P : ℝ → H →L[ℂ] H) (M : ℝ) (hP : SpectralEnergyFamily K P M)
    (i : I) (g : H) (hg : g ∈ formDomain K) :
    Tendsto (fun s : ℝ => s⁻¹ * ((inner ℂ (K.basis i) g).re -
      (inner ℂ (K.basis i) (P s g)).re))
      (𝓝[>] 0) (𝓝 (K.energy i * (inner ℂ (K.basis i) g).re)) := by
  have he := SDX036.basis_mem_formDomain K i
  have heg := SDX021.formDomain_add K he hg
  have hh := (((hP.2.2.2.2.2.2 _ heg).sub (hP.2.2.2.2.2.2 _ he)).sub
    (hP.2.2.2.2.2.2 _ hg)).div_const 2
  rw [basis_formValue_add K i g hg] at hh
  convert hh.congr' ?_ using 1
  · congr 1
    ring
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h := energyDefect_add (P s) (hP.2.2.2.1 s (le_of_lt hs)) (K.basis i) g
    dsimp only [energyDefect] at h
    linear_combination (s⁻¹ / 2) * h

end SFLean.Full.W.WSFK02
