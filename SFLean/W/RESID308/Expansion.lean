module

public import SFLean.W.RESID308.Hilbert
public import SFLean.Full.Contrib.CMM07.SpectralGaps

@[expose] public section

noncomputable section
open scoped Topology BigOperators

namespace SFLean.Full.W.RESID308
open SFLean.Full.Operators SFLean.Full.Thermal.Sandwich
open SFLean.Full.Operators.Fix.Reuse.OPW062

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.ofReal_pow]
  exact Complex.conj_mul' z

omit [CompleteSpace H] in
theorem coefficient_squares (k : HilbertBasis I ℂ H) (f : H) :
    Summable (fun i => ‖inner ℂ (k i) f‖ ^ 2) := by
  have ht := ((k.hasSum_inner_mul_inner f f).mapL Complex.reCLM).summable
  convert ht using 1
  ext i
  change _ = (inner ℂ f (k i) * inner ℂ (k i) f).re
  rw [← inner_conj_symm f, starRingEnd_apply, star_mul_self, Complex.ofReal_re]

/-- A positive scalar shift preserves the absolute spectral form domain. -/
theorem shifted_domain (K : Hamiltonian H I) {c : ℝ} (hc : 0 < c)
    (hp : ∀ i, 0 < K.energy i + c) (f : H) :
    f ∈ formDomain K ↔
      Summable (fun i => (K.energy i + c) * ‖inner ℂ (K.basis i) f‖ ^ 2) := by
  have hs := (coefficient_squares K.basis f).mul_left c
  constructor
  · intro hf
    exact (hf.add hs).of_nonneg_of_le
      (fun i => mul_nonneg (hp i).le (sq_nonneg _))
      (fun i => by
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (K.energy i))
          (sq_nonneg ‖inner ℂ (K.basis i) f‖)])
  · intro hf
    apply (hf.add hs).of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    intro i
    have hb : |K.energy i| ≤ K.energy i + c + c := by
      apply abs_le.mpr
      constructor <;> linarith [hp i]
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖inner ℂ (K.basis i) f‖)]

theorem WeakEigenbasisFormExpansionStatement_holds :
    SFLean.Full.Contrib.CMM07.WeakEigenbasisFormExpansionStatement := by
  classical
  intro H _ _ _ ι _ D q b I K u hq hb hu hus hweak
  obtain ⟨Q, rfl⟩ := hq.2.1
  let : CompleteSpace Q := hq.1.completeSpace_coe
  obtain ⟨c, δ, M, hc, hδ, hM, hbounds⟩ := positive_shift (Q : Set _) q hq
  let B := shiftedPair Q q b hb c
  let j := scalarMap Q
  let e : I → Q := fun i => ⟨u i, hu i⟩
  have hj : Function.Injective j := by
    intro x y hxy
    apply Subtype.ext
    exact hq.2.2.1 x.property y.property hxy
  have he (i) : j (e i) = K.basis i := hus i
  have hw (v : Q) (i) : B v (e i) =
      ((K.energy i + c : ℝ) : ℂ) * inner ℂ (j v) (K.basis i) := by
    change b v (u i) + (c : ℂ) * inner ℂ (scalar (v : FormJet H ι)) (scalar (u i)) = _
    rw [hweak i v v.property, hus, Complex.ofReal_add]
    change _ = ((K.energy i : ℂ) + (c : ℂ)) *
      inner ℂ (scalar (v : FormJet H ι)) (K.basis i)
    ring
  have hp (i) : 0 < K.energy i + c := by
    have hn : e i ≠ 0 := by
      intro hz
      have hz' : K.basis i = 0 := by rw [← he, hz, map_zero]
      exact K.basis.orthonormal.ne_zero i hz'
    have hlow : δ * ‖e i‖ ^ 2 ≤ (B (e i) (e i)).re := by
      simpa only [B, shiftedPair_diagonal, Complex.ofReal_re, Submodule.norm_coe] using
        (hbounds (e i) (e i).property).1
    rw [hw, he, orthonormal_iff_ite.mp K.basis.orthonormal, ite_eq_left rfl, mul_one,
      Complex.ofReal_re] at hlow
    exact (mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hn))).trans_le hlow
  obtain ⟨hdom, hpair⟩ := coercive_expansion B
    (shiftedPair_symm Q q b hb c) hδ hM
    (fun v => by
      simpa only [B, shiftedPair_diagonal, Complex.ofReal_re, Submodule.norm_coe] using
        (hbounds v v.property).1)
    (fun v => by
      simpa only [B, shiftedPair_diagonal, Complex.ofReal_re, Submodule.norm_coe] using
        (hbounds v v.property).2)
    j hj K.basis e (fun i => K.energy i + c) hp he hw
  constructor
  · intro f
    rw [shifted_domain K hc hp f, hdom]
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, v.property, hv⟩
    · rintro ⟨v, hv, hvs⟩
      exact ⟨⟨v, hv⟩, hvs⟩
  · intro v hv z hz
    have ht := (hpair ⟨v, hv⟩ ⟨z, hz⟩).sub
      ((K.basis.hasSum_inner_mul_inner (scalar v) (scalar z)).mul_left (c : ℂ))
    have ht' : HasSum (fun i => (K.energy i : ℂ) *
        star (inner ℂ (K.basis i) (scalar v)) * inner ℂ (K.basis i) (scalar z))
        (b v z) := by
      convert ht using 1
      · ext i
        change _ = (((K.energy i + c : ℝ) : ℂ) *
          star (inner ℂ (K.basis i) (scalar v)) * inner ℂ (K.basis i) (scalar z) -
          (c : ℂ) * (inner ℂ (scalar v) (K.basis i) * inner ℂ (K.basis i) (scalar z)))
        rw [← inner_conj_symm (scalar v), starRingEnd_apply, Complex.ofReal_add]
        ring
      · change b v z = b v z + (c : ℂ) * inner ℂ (scalar v) (scalar z) -
          (c : ℂ) * inner ℂ (scalar v) (scalar z)
        ring
    exact ht'.tsum_eq

end SFLean.Full.W.RESID308
