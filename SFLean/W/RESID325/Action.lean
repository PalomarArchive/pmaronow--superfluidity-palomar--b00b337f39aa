module

public import SFLean.W.RESID325.Pairing
public import SFLean.W.RESID325.Spectral
public import SFLean.W.THX002.Symmetry

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID325
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID221

/-- Integrating the second-endpoint average against a symmetric scalar does nothing. -/
theorem bose_integral_eq_labelled {g : Geometry} {r t : ℝ} {j : ℕ}
    {W : Point → ℝ} (h : HeatKernelData g) {v : Jet g j}
    (hv : v ∈ formDomain g r j univ true) (X : Config j)
    (hint : Integrable (fun Y => (h.labelled r j W t X Y : ℂ) * v.1 Y)
      (configLaw g j)) :
    (∫ Y, boseKernel g h r j W t X Y * v.1 Y ∂configLaw g j) =
      ∫ Y, (h.labelled r j W t X Y : ℂ) * v.1 Y ∂configLaw g j := by
  have hsym (π : Equiv.Perm (Fin j)) := THX002.formDomain_scalar_permute hv π
  have hi (π : Equiv.Perm (Fin j)) : Integrable
      (fun Y => (h.labelled r j W t X (fun i => Y (π i)) : ℂ) * v.1 Y)
      (configLaw g j) := by
    apply ((THW079.permuteConfig_preserving g π).integrable_comp_of_integrable hint).congr
    filter_upwards [hsym π] with Y hY
    change (h.labelled r j W t X (fun i => Y (π i)) : ℂ) * v.1 (fun i => Y (π i)) = _
    rw [hY]
  have he (π : Equiv.Perm (Fin j)) :
      (∫ Y, (h.labelled r j W t X (fun i => Y (π i)) : ℂ) * v.1 Y ∂configLaw g j) =
        ∫ Y, (h.labelled r j W t X Y : ℂ) * v.1 Y ∂configLaw g j := by
    calc
      _ = ∫ Y, (h.labelled r j W t X (fun i => Y (π i)) : ℂ) *
          v.1 (fun i => Y (π i)) ∂configLaw g j := by
        apply integral_congr_ae
        filter_upwards [hsym π] with Y hY
        rw [hY]
      _ = _ := (THW079.permuteConfig_preserving g π).integral_comp
        (OAI.HardSphere.permuteLift π).toHomeomorph.measurableEmbedding
        (fun Y => (h.labelled r j W t X Y : ℂ) * v.1 Y)
  simp only [boseKernel, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_sum, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun π _ => hi π)]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hn : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simp only [Complex.ofReal_natCast, inv_mul_cancel₀ hn, one_mul]

/-- The labelled resolution gives pointwise heat action on any symmetric weak eigenjet. -/
theorem labelled_eigenvector_action {g : Geometry} (h : HeatKernelData g)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h)
    {r t a : ℝ} {j : ℕ} {W : Point → ℝ}
    (hr : 0 < r) (hj : 0 < j) (hW : boundedField W) (ht : 0 < t)
    {v : Jet g j} (hv : weakEigenvector g r j W a v)
    (hne : ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1) :
    ∀ᵐ X ∂configLaw g j,
      Integrable (fun Y => (h.labelled r j W t X Y : ℂ) * v.1 Y) (configLaw g j) ∧
      (∫ Y, (h.labelled r j W t X Y : ℂ) * v.1 Y ∂configLaw g j) =
        (Real.exp (-t * a) : ℂ) * v.1 X := by
  let := THW079.configLaw_sigmaFinite g j
  obtain ⟨E, w, _, _, ho, hc, _, he, hp⟩ := (hres.2 r j W hr hj hW).2.2 hne
  have hi (u : Scalar g j) := (hp t ht u v.1).1
  have ha (u : Scalar g j) :
      (∫ Z : Config j × Config j, star (u Z.1) * (h.labelled r j W t Z.1 Z.2 : ℂ) *
        v.1 Z.2 ∂(configLaw g j).prod (configLaw g j)) =
      inner ℂ u ((Real.exp (-t * a) : ℂ) • v.1) :=
    (hp t ht u v.1).2.2.trans (spectral_pairing_eigenvector hW hv E w ho hc he u)
  filter_upwards [fibers_of_pairing (fun X Y => (h.labelled r j W t X Y : ℂ)) v.1 hi,
    action_of_pairing (fun X Y => (h.labelled r j W t X Y : ℂ)) v.1
      ((Real.exp (-t * a) : ℂ) • v.1) hi ha,
    Lp.coeFn_smul (Real.exp (-t * a) : ℂ) v.1] with X hX ha hs
  exact ⟨hX, ha.trans hs⟩

end SFLean.Full.W.RESID325
