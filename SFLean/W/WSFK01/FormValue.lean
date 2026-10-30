module

public import SFLean.W.WSFK01.Pairings
public import SFLean.W.WSFK01.Carrier

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.WSFK01
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT
open SFLean.Full.W.WSFK

theorem integral_norm_sq {X : Type} [MeasurableSpace X] (μ : Measure X) (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  calc
    _ = ∫ x, inner ℝ (f x) (f x) ∂μ := by simp only [real_inner_self_eq_norm_sq]
    _ = inner ℝ f f := (L2.inner_def f f).symm
    _ = _ := real_inner_self_eq_norm_sq f

variable {N C : ℕ} {L : Length} (B : ColorGeometry (Torus L) N C)
  (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L)) (σ : Assignment N C)

theorem potentialIntegral_transport
    (V : Defs.Paths.Configuration N L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M) (f : SectorSpace B σ) :
    (∫ x, flatPotential B σ V x * ‖extendL2 B hgeometry σ f x‖ ^ 2
      ∂Contrib.BHYP.periodicLaw (Direction N) L) =
      sectorGap B σ * ‖f‖ ^ 2 +
        ∫ x, V x * ‖f x‖ ^ 2 ∂B.law.restrict (colorAllowed B σ) := by
  let F := fun x => flatPotential B σ V x * ‖extendL2 B hgeometry σ f x‖ ^ 2
  have hs : ∀ᵐ x ∂Contrib.BHYP.periodicLaw (Direction N) L,
      x ∉ flatAllowed B σ → F x = 0 := by
    filter_upwards [extendL2_supported B hgeometry σ f] with x hx hout
    simp only [F, hx hout, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have heq : (fun x => F (flatten N L x)) =ᵐ[B.law.restrict (colorAllowed B σ)]
      fun x => (sectorGap B σ + V x) * ‖f x‖ ^ 2 := by
    filter_upwards [extendL2_coe_flatten B hgeometry σ f] with x hx
    simp only [F, flatPotential, Homeomorph.symm_apply_apply, hx]
  have hn : Integrable (fun x => ‖f x‖ ^ 2) (B.law.restrict (colorAllowed B σ)) :=
    (Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)
  have hv : Integrable (fun x => V x * ‖f x‖ ^ 2)
      (B.law.restrict (colorAllowed B σ)) :=
    hn.bdd_mul hV.aestronglyMeasurable (Eventually.of_forall hM)
  calc
    ∫ x, F x ∂Contrib.BHYP.periodicLaw (Direction N) L =
        ∫ x in flatAllowed B σ, F x ∂Contrib.BHYP.periodicLaw (Direction N) L :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero hs).symm
    _ = ∫ x, F (flatten N L x) ∂B.law.restrict (colorAllowed B σ) :=
      ((flatten_restrict_preserving B hgeometry σ).integral_comp
        (flattenMeasurable N L).measurableEmbedding F).symm
    _ = ∫ x, (sectorGap B σ + V x) * ‖f x‖ ^ 2 ∂B.law.restrict (colorAllowed B σ) :=
      integral_congr_ae heq
    _ = _ := by
      simp_rw [add_mul]
      rw [integral_add (hn.const_mul _) hv, integral_const_mul, integral_norm_sq]

theorem sectorKineticPair_self_re
    (grad : SectorSpace B σ → Direction N → SectorSpace B σ) (f : SectorSpace B σ) :
    (sectorKineticPair B 3 σ grad f f).re =
      (∑ p : Direction N, flatRates σ p * ‖grad f p‖ ^ 2) + sectorGap B σ * ‖f‖ ^ 2 := by
  have hre (g : SectorSpace B σ) : (inner ℂ g g).re = ‖g‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) g
  simp only [sectorKineticPair, Complex.add_re, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
  rw [Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  rfl

theorem transported_formValue
    (D : Fix2.SAND.SectorData (d := 3) B)
    (hD : Fix2.SAND.DirichletLinked B (torusCharts L) 3 D)
    (V : Defs.Paths.Configuration N L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M)
    (K : Hamiltonian (SectorSpace B σ) (D.index σ))
    (hfield : fieldLinked B D σ V K) (f : SectorSpace B σ) (hf : f ∈ formDomain K) :
    Contrib.BHYP.scalarForm (Contrib.BHYP.periodicLaw (Direction N) L)
      (flatRates σ) (flatPotential B σ V)
      (Fix2.MAG.mapJet (extendL2 B hgeometry σ)
        (assembledJet B σ f (D.grad σ f))) = formValue K f := by
  have hfD : f ∈ formDomain (D.K σ) := hfield.1 ▸ hf
  obtain ⟨hi, hp⟩ := hfield.2 f hf f hf
  have hr :
      (∫ x, star (f x) * (V x : ℂ) * f x ∂B.law.restrict (colorAllowed B σ)).re =
        ∫ x, V x * ‖f x‖ ^ 2 ∂B.law.restrict (colorAllowed B σ) := by
    change Complex.reCLM (∫ x, star (f x) * (V x : ℂ) * f x
      ∂B.law.restrict (colorAllowed B σ)) = _
    rw [← Complex.reCLM.integral_comp_comm hi]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change (star (f x) * (V x : ℂ) * f x).re = V x * ‖f x‖ ^ 2
    have he : star (f x) * (V x : ℂ) * f x =
        (V x : ℂ) * (star (f x) * f x) := by ring
    rw [he, Complex.star_def, Complex.conj_mul']
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [formValue, hp, Complex.add_re, hD.2 σ |>.2.2 f hfD f hfD,
    sectorKineticPair_self_re, hr]
  unfold Contrib.BHYP.scalarForm
  change (∑ p, flatRates σ p * ‖extendL2 B hgeometry σ (D.grad σ f p)‖ ^ 2) +
    (∫ x, flatPotential B σ V x * ‖extendL2 B hgeometry σ f x‖ ^ 2
      ∂Contrib.BHYP.periodicLaw (Direction N) L) = _
  simp_rw [extendL2_norm]
  rw [potentialIntegral_transport B hgeometry σ V hV M hM f]
  ring

end SFLean.Full.W.WSFK01
