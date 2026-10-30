module

public import SFLean.W.RESID327.PairingTransforms
public import SFLean.Full.Contrib.RESID327.KernelNodes

@[expose] public section

noncomputable section
open Classical MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID327
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID327

theorem scalar_separable (g : Geometry) (j : ℕ) : SeparableSpace (Scalar g j) := by
  let := THW079.configLaw_sigmaFinite g j
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

theorem kernel_symmetry_of_heatPairings (g : Geometry) (j : ℕ)
    (k : Config j → Config j → ℝ) (a : ℕ → ℝ) (v : ℕ → Jet g j) (t : ℝ)
    (hk : MemLp (fun z : Config j × Config j => (k z.1 z.2 : ℂ))
      2 ((configLaw g j).prod (configLaw g j)))
    (hpair : ∀ u w : Scalar g j,
      pairIntegral (configLaw g j) (fun x y => (k x y : ℂ)) u w =
        ∑' m, (Real.exp (-t*a m) : ℂ) * inner ℂ u (v m).1 * inner ℂ (v m).1 w) :
    ∀ᵐ x ∂configLaw g j, ∀ᵐ y ∂configLaw g j, (k y x : ℂ) = (k x y : ℂ) := by
  let := THW079.configLaw_sigmaFinite g j
  let := scalar_separable g j
  apply kernel_eq_of_pairings
    (k := fun x y => (k y x : ℂ)) (l := fun x y => (k x y : ℂ))
    (SDX025.kernel_swap_memLp (k := fun x y => (k x y : ℂ)) hk) hk
  intro w u
  change pairIntegral (configLaw g j) (fun x y => (k y x : ℂ)) u w =
    pairIntegral (configLaw g j) (fun x y => (k x y : ℂ)) u w
  rw [pairIntegral_swap, hpair, heatSeries_conj, hpair]

theorem kernel_covariance_of_heatPairings (g : Geometry) (j : ℕ)
    (k : Config j → Config j → ℝ) (a : ℕ → ℝ) (v : ℕ → Jet g j) (t : ℝ)
    (hk : MemLp (fun z : Config j × Config j => (k z.1 z.2 : ℂ))
      2 ((configLaw g j).prod (configLaw g j)))
    (hpair : ∀ u w : Scalar g j,
      pairIntegral (configLaw g j) (fun x y => (k x y : ℂ)) u w =
        ∑' m, (Real.exp (-t*a m) : ℂ) * inner ℂ u (v m).1 * inner ℂ (v m).1 w)
    (hperm : ∀ π : Equiv.Perm (Fin j), ∀ u w : Scalar g j,
      (∑' m, (Real.exp (-t*a m) : ℂ) *
        inner ℂ (THW079.permutationCLM g π u) (v m).1 *
        inner ℂ (v m).1 (THW079.permutationCLM g π w)) =
      ∑' m, (Real.exp (-t*a m) : ℂ) * inner ℂ u (v m).1 * inner ℂ (v m).1 w) :
    ∀ π : Equiv.Perm (Fin j), ∀ᵐ x ∂configLaw g j, ∀ᵐ y ∂configLaw g j,
      (k (THW079.permuteConfig π x) (THW079.permuteConfig π y) : ℂ) = (k x y : ℂ) := by
  let := THW079.configLaw_sigmaFinite g j
  let := scalar_separable g j
  intro π
  have hkπ := hk.comp_measurePreserving
    ((THW079.permuteConfig_preserving g π).prod (THW079.permuteConfig_preserving g π))
  apply kernel_eq_of_pairings
    (k := fun x y => (k (THW079.permuteConfig π x) (THW079.permuteConfig π y) : ℂ))
    (l := fun x y => (k x y : ℂ)) hkπ hk
  intro w u
  change pairIntegral (configLaw g j)
    (fun x y => (k (THW079.permuteConfig π x) (THW079.permuteConfig π y) : ℂ)) u w =
    pairIntegral (configLaw g j) (fun x y => (k x y : ℂ)) u w
  rw [pairIntegral_diagonal g π (fun x y => (k x y : ℂ)), hpair, hperm, hpair]

theorem twisted_transpose (g : Geometry) {j : ℕ} (k : Config j → Config j → ℝ)
    (hm : Measurable (Function.uncurry k)) (π : Equiv.Perm (Fin j))
    (hs : ∀ᵐ x ∂configLaw g j, ∀ᵐ y ∂configLaw g j, (k y x : ℂ) = (k x y : ℂ))
    (hc : ∀ᵐ x ∂configLaw g j, ∀ᵐ y ∂configLaw g j,
      (k (THW079.permuteConfig π x) (THW079.permuteConfig π y) : ℂ) = (k x y : ℂ)) :
    ∀ᵐ x ∂configLaw g j, ∀ᵐ z ∂configLaw g j,
      (k z (THW079.permuteConfig π x) : ℂ) = (k x (THW079.permuteConfig π⁻¹ z) : ℂ) := by
  let := THW079.configLaw_sigmaFinite g j
  have hmeas : MeasurableSet {z : Config j × Config j |
      (k (THW079.permuteConfig π z.1) (THW079.permuteConfig π z.2) : ℂ) =
        (k z.1 z.2 : ℂ)} := by
    apply measurableSet_eq_fun
    · exact Complex.measurable_ofReal.comp
        (hm.comp ((permutationEquiv_preserving g π).measurable.prodMap
          (permutationEquiv_preserving g π).measurable))
    · exact Complex.measurable_ofReal.comp hm
  have hswap := (ae_ae_comm hmeas).mp hc
  filter_upwards [hs, hswap] with x hsx hcx
  filter_upwards [(THW079.permuteConfig_preserving g π⁻¹).quasiMeasurePreserving.ae_eq_comp hsx,
    (THW079.permuteConfig_preserving g π⁻¹).quasiMeasurePreserving.ae hcx] with z hsz hcz
  have hcz' : (k z (THW079.permuteConfig π x) : ℂ) =
      (k (THW079.permuteConfig π⁻¹ z) x : ℂ) := by
    have hcancel : THW079.permuteConfig π (THW079.permuteConfig π⁻¹ z) = z := by
      ext i
      simp [THW079.permuteConfig]
    rwa [hcancel] at hcz
  exact hcz'.trans hsz

theorem labelled_kernel_laws
    (hperm : LabelledSpectralPermutationStatement)
    (p : Parameters) (hp : parametersValid p) (h : HeatKernelData p.geometry)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    (hpos : KernelPositivityStatement p.geometry h) (n : ℕ) (W : Point → ℝ)
    (hW : boundedField W)
    (hne : ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1)
    (hk : MemLp (fun z : Config (n+1) × Config (n+1) =>
        (h.labelled (radius p) (n+1) W (p.T⁻¹/2) z.1 z.2 : ℂ))
      2 ((configLaw p.geometry (n+1)).prod (configLaw p.geometry (n+1)))) :
    ∀ π : Equiv.Perm (Fin (n+1)), ∀ᵐ x ∂configLaw p.geometry (n+1),
      ∀ᵐ z ∂configLaw p.geometry (n+1),
        (h.labelled (radius p) (n+1) W (p.T⁻¹/2) z (THW079.permuteConfig π x) : ℂ) =
        (h.labelled (radius p) (n+1) W (p.T⁻¹/2) x (THW079.permuteConfig π⁻¹ z) : ℂ) := by
  have hr : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have ht : 0 < p.T⁻¹/2 := half_pos (inv_pos.mpr hp.2.2.2.1)
  obtain ⟨a, v, ha, hdiv, hon, hc, _, hv, hkernel⟩ :=
    (hres.2 (radius p) (n+1) W hr (by omega) hW).2.2 hne
  have hpair (u w : Scalar p.geometry (n+1)) := (hkernel (p.T⁻¹/2) ht u w).2.2
  have hsym := kernel_symmetry_of_heatPairings p.geometry (n+1)
    (h.labelled (radius p) (n+1) W (p.T⁻¹/2)) a v (p.T⁻¹/2) hk hpair
  have hcov := kernel_covariance_of_heatPairings p.geometry (n+1)
    (h.labelled (radius p) (n+1) W (p.T⁻¹/2)) a v (p.T⁻¹/2) hk hpair
    (hperm p.geometry hp.1 (radius p) (n+1) W hr (by omega) hW a v
      ⟨ha, hdiv, hon, hc, hv⟩ (p.T⁻¹/2) ht)
  intro π
  exact twisted_transpose p.geometry _ (hpos _ _ _ _ hr hW ht).1 π hsym (hcov π)

end SFLean.Full.W.RESID327
