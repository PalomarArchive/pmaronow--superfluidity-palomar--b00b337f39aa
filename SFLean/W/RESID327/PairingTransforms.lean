module

public import SFLean.W.RESID327.KernelUniqueness
public import SFLean.W.THW079.Configuration

@[expose] public section

noncomputable section
open Classical MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID327
open SFLean.Full.Thermal.Energy

def permutationEquiv {j : ℕ} (π : Equiv.Perm (Fin j)) : Config j ≃ᵐ Config j where
  toFun := THW079.permuteConfig π
  invFun := THW079.permuteConfig π⁻¹
  left_inv X := by ext i; simp [THW079.permuteConfig]
  right_inv X := by ext i; simp [THW079.permuteConfig]
  measurable_toFun := by
    change Measurable (fun X : Config j => fun i => X (π i))
    fun_prop
  measurable_invFun := by
    change Measurable (fun X : Config j => fun i => X (π⁻¹ i))
    fun_prop

theorem permutationEquiv_preserving (g : Geometry) {j : ℕ}
    (π : Equiv.Perm (Fin j)) :
    MeasurePreserving (permutationEquiv π) (configLaw g j) (configLaw g j) :=
  THW079.permuteConfig_preserving g π

def pairIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (k : X → X → ℂ) (u w : Lp ℂ 2 μ) : ℂ :=
  ∫ z : X × X, star (u z.1) * k z.1 z.2 * w z.2 ∂μ.prod μ

theorem pairIntegral_diagonal (g : Geometry) {j : ℕ}
    (π : Equiv.Perm (Fin j)) (k : Config j → Config j → ℂ)
    (u w : Scalar g j) :
    pairIntegral (configLaw g j)
      (fun X Y => k (THW079.permuteConfig π X) (THW079.permuteConfig π Y)) u w =
    pairIntegral (configLaw g j) k
      (THW079.permutationCLM g π⁻¹ u) (THW079.permutationCLM g π⁻¹ w) := by
  let := THW079.configLaw_sigmaFinite g j
  let e := (permutationEquiv π).prodCongr (permutationEquiv π)
  have he : MeasurePreserving e ((configLaw g j).prod (configLaw g j))
      ((configLaw g j).prod (configLaw g j)) :=
    (permutationEquiv_preserving g π).prod (permutationEquiv_preserving g π)
  have hrep : pairIntegral (configLaw g j) k
      (THW079.permutationCLM g π⁻¹ u) (THW079.permutationCLM g π⁻¹ w) =
      ∫ z : Config j × Config j,
        star (u (THW079.permuteConfig π⁻¹ z.1)) * k z.1 z.2 *
          w (THW079.permuteConfig π⁻¹ z.2)
        ∂(configLaw g j).prod (configLaw g j) := by
    apply integral_congr_ae
    filter_upwards [quasiMeasurePreserving_fst.tendsto_ae.eventually
      (THW079.coe_permutationCLM g π⁻¹ u),
      quasiMeasurePreserving_snd.tendsto_ae.eventually (THW079.coe_permutationCLM g π⁻¹ w)]
      with z hu hw
    rw [hu, hw]
  rw [hrep, ← he.integral_comp' (f := e)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change star (u z.1) * k (THW079.permuteConfig π z.1) (THW079.permuteConfig π z.2) * w z.2 =
      star (u (THW079.permuteConfig π⁻¹ (THW079.permuteConfig π z.1))) *
        k (THW079.permuteConfig π z.1) (THW079.permuteConfig π z.2) *
          w (THW079.permuteConfig π⁻¹ (THW079.permuteConfig π z.2))
    have hcancel (X : Config j) :
        THW079.permuteConfig π⁻¹ (THW079.permuteConfig π X) = X := by
      ext i
      simp [THW079.permuteConfig]
    rw [hcancel, hcancel]

theorem pairIntegral_swap {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (k : X → X → ℝ) (u w : Lp ℂ 2 μ) :
    pairIntegral μ (fun x y => (k y x : ℂ)) u w =
      star (pairIntegral μ (fun x y => (k x y : ℂ)) w u) := by
  simp only [pairIntegral, Complex.star_def]
  rw [← integral_conj]
  rw [← Measure.measurePreserving_swap.integral_comp'
    (f := (MeasurableEquiv.prodComm : X × X ≃ᵐ X × X))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change (starRingEnd ℂ) (u z.2) * (k z.1 z.2 : ℂ) * w z.1 =
      (starRingEnd ℂ) ((starRingEnd ℂ) (w z.1) * (k z.1 z.2 : ℂ) * u z.2)
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring

theorem heatSeries_conj {g : Geometry} {j : ℕ} (a : ℕ → ℝ)
    (v : ℕ → Jet g j) (t : ℝ) (u w : Scalar g j) :
    star (∑' k, (Real.exp (-t*a k) : ℂ) *
      inner ℂ w (v k).1 * inner ℂ (v k).1 u) =
      ∑' k, (Real.exp (-t*a k) : ℂ) *
        inner ℂ u (v k).1 * inner ℂ (v k).1 w := by
  simp only [Complex.star_def]
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro k
  simp only [map_mul, inner_conj_symm, Complex.conj_ofReal]
  ring

end SFLean.Full.W.RESID327
