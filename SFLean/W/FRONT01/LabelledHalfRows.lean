module

public import SFLean.W.RESID4.Rows
public import SFLean.W.RESID4.Trace
public import SFLean.W.RESID4.Permutation
public import SFLean.W.RESID327.PairingTransforms
public import SFLean.W.RESID415S.SpectralOrder
public import SFLean.W.CCAL68.Projection
public import SFLean.W.THW008.L2Slice
public import SFLean.Full.Contrib.CCAL68.Rows

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FRONT01
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL68
open SFLean.Full.Contrib.RESID220
open SFLean.Full.W.THW018

theorem inner_reindex_inverse_of_real (g : Geometry) (j : ℕ)
    (f : Scalar g j) (hf : ∀ᵐ X ∂configLaw g j, (f X).im = 0)
    (π : Equiv.Perm (Fin j)) :
    inner ℂ f (reindexScalar g j π f) =
      inner ℂ f (reindexScalar g j π⁻¹ f) := by
  have hrealInv : ∀ᵐ X ∂configLaw g j,
      (reindexScalar g j π⁻¹ f X).im = 0 := by
    filter_upwards [reindexScalar_ae g j π⁻¹ f,
      (reindex_measurePreserving g j π⁻¹).quasiMeasurePreserving.ae hf] with X hcomp hX
    rw [hcomp]
    exact hX
  have him : (inner ℂ f (reindexScalar g j π⁻¹ f)).im = 0 := by
    rw [L2.inner_def]
    change RCLike.im (∫ X, inner ℂ (f X) (reindexScalar g j π⁻¹ f X)
      ∂configLaw g j) = 0
    rw [← integral_im (L2.integrable_inner f (reindexScalar g j π⁻¹ f))]
    apply integral_eq_zero_of_ae
    filter_upwards [hf, hrealInv] with X hX hY
    have hx : f X = ((f X).re : ℂ) := by
      apply Complex.ext <;> simp [hX]
    have hy : reindexScalar g j π⁻¹ f X =
        ((reindexScalar g j π⁻¹ f X).re : ℂ) := by
      apply Complex.ext <;> simp [hY]
    rw [RCLike.inner_apply]
    change (reindexScalar g j π⁻¹ f X * star (f X)).im = 0
    rw [hx, hy]
    simp
  have hcomp : reindexScalar g j π (reindexScalar g j π⁻¹ f) = f := by
    rw [SFLean.Full.W.CCAL68.reindexScalar_comp, mul_inv_cancel]
    apply Lp.ext
    filter_upwards [reindexScalar_ae g j 1 f] with X hX
    simpa using hX
  have hmap := (reindexScalar g j π).inner_map_map f (reindexScalar g j π⁻¹ f)
  rw [hcomp] at hmap
  have hstar : star (inner ℂ f (reindexScalar g j π⁻¹ f)) =
      inner ℂ f (reindexScalar g j π⁻¹ f) := by
    have hz : inner ℂ f (reindexScalar g j π⁻¹ f) =
        ((inner ℂ f (reindexScalar g j π⁻¹ f)).re : ℂ) := by
      apply Complex.ext
      · simp
      · exact him
    rw [hz]
    simp
  calc
    inner ℂ f (reindexScalar g j π f) =
        star (inner ℂ (reindexScalar g j π f) f) := by
          simpa using (inner_conj_symm (𝕜 := ℂ)
            (x := f) (y := reindexScalar g j π f))
    _ = star (inner ℂ f (reindexScalar g j π⁻¹ f)) := by rw [hmap]
    _ = inner ℂ f (reindexScalar g j π⁻¹ f) := hstar

theorem LabelledHalfRowsStatement_holds :
    SFLean.Full.Contrib.CCAL68.LabelledHalfRowsStatement := by
  intro p h hp hres j hj W hW
  let g := p.geometry
  let μ := configLaw g j
  let r := radius p
  let t := p.T⁻¹ / 2
  let K : Config j → Config j → ℝ := h.labelled r j W t
  have hr : 0 < r := div_pos hp.2.2.1 hp.2.2.2.2
  have ht : 0 < t := half_pos (inv_pos.mpr hp.2.2.2.1)
  letI := SFLean.Full.W.THW079.configLaw_sigmaFinite g j
  by_cases hne : ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1
  · obtain ⟨a, v, ha, hdiv, horth, hclosure, hminmax, hweak, hkernel⟩ :=
      (hres.2 r j W hr hj hW).2.2 hne
    have hfam : LabelledEigenfamily g r j W a v :=
      ⟨ha, hdiv, horth, hclosure, hweak⟩
    have htrace := SFLean.Full.W.RESID4.RESID330_LabelledHeatTraceSummabilityStatement_holds
      g hp.1 r j W hr hj hW a v hfam t ht
    have hk : MemLp (fun z : Config j × Config j => (K z.1 z.2 : ℂ))
        2 (μ.prod μ) :=
      SFLean.Full.W.RESID4.labelled_kernel_memLp_of_trace
        SFLean.Full.W.RESID4.RESID330_LabelledHeatTraceSummabilityStatement_holds
        g hp.1 h hres r j W t hr hj hW ht hne
    have hm : Measurable (Function.uncurry K) :=
      (hres.2 r j W hr hj hW).1 t ht
    have hrowMeas : StronglyMeasurable
        (fun z : Config j × Config j => (K z.2 z.1 : ℂ)) :=
      (Complex.measurable_ofReal.comp (hm.comp measurable_swap)).stronglyMeasurable
    have hkSwap : MemLp (fun z : Config j × Config j => (K z.2 z.1 : ℂ))
        2 (μ.prod μ) := hk.comp_measurePreserving Measure.measurePreserving_swap
    let f : Config j → Scalar g j := fun X =>
      SFLean.Full.W.THW008.sliceL2 μ
        (fun z : Config j × Config j => (K z.2 z.1 : ℂ)) X
    have hf : StronglyMeasurable f :=
      SFLean.Full.W.THW008.sliceL2_stronglyMeasurable μ hrowMeas
    have hrows := SFLean.Full.W.THW008.sliceL2_memLp_ae μ μ hrowMeas hkSwap
    have hrep : ∀ᵐ X ∂μ, ∀ᵐ Y ∂μ,
        (f X : Config j → ℂ) Y = (K X Y : ℂ) := by
      filter_upwards [hrows] with X hX
      filter_upwards [SFLean.Full.W.THW008.sliceL2_coe μ
        (f := fun z : Config j × Config j => (K z.2 z.1 : ℂ)) (y := X) hX]
        with Y hY
      simpa only [f, Prod.snd, Prod.fst] using hY
    have hrealRows : ∀ᵐ X ∂μ, ∀ᵐ Z ∂μ, (f X Z).im = 0 := by
      filter_upwards [hrep] with X hX
      filter_upwards [hX] with Z hZ
      rw [hZ]
      simp
    have hsumPermutation :=
      SFLean.Full.W.RESID4.LabelledSpectralPermutationStatement_of_ContainerHeatTraceStatement
        SFLean.Full.W.RESID4.ContainerHeatTraceStatement_holds
    have hpair (u w : Scalar g j) :
        SFLean.Full.W.RESID327.pairIntegral μ
          (fun X Y => (K X Y : ℂ)) u w =
          ∑' k, (Real.exp (-t * a k) : ℂ) * inner ℂ u (v k).1 *
            inner ℂ (v k).1 w := by
      change (∫ z : Config j × Config j, star (u z.1) *
        (K z.1 z.2 : ℂ) * w z.2 ∂(μ.prod μ)) = _
      exact (hkernel t ht u w).2.2
    let k : Config j → Config j → ℂ := fun X Y => (K X Y : ℂ)
    have hkC : MemLp (Function.uncurry k) 2 (μ.prod μ) := by
      change MemLp (fun z : Config j × Config j => (K z.1 z.2 : ℂ))
        2 (μ.prod μ)
      exact hk
    have hmC : Measurable (Function.uncurry k) :=
      Complex.measurable_ofReal.comp hm
    letI := SFLean.Full.W.RESID327.scalar_separable g j
    have hkNonnegative : ∀ᵐ z : Config j × Config j ∂(μ.prod μ),
        SFLean.Full.Contrib.RESID415S.Nonnegative (k z.1 z.2) := by
      apply SFLean.Full.W.RESID415S.kernel_nonnegative_of_pairings hmC hkC
      intro u w hu hw
      change SFLean.Full.Contrib.RESID415S.Nonnegative
        (SFLean.Full.W.RESID327.pairIntegral μ
          (fun X Y => (K X Y : ℂ)) u w)
      rw [hpair]
      exact SFLean.Full.W.RESID415S.heat_pairing_nonnegative_of_maximum
        SFLean.Full.W.RESID415S.NativeWeakMaximumStatement_holds hp.1 hr hj hW
        hfam ht u w hu hw
    have hposSet : MeasurableSet {z : Config j × Config j |
        SFLean.Full.Contrib.RESID415S.Nonnegative (k z.1 z.2)} :=
      SFLean.Full.W.RESID415S.nonnegative_closed.measurableSet.preimage
        (hmC.comp measurable_id)
    have hposRows : ∀ᵐ X ∂μ, ∀ᵐ Z ∂μ,
        SFLean.Full.Contrib.RESID415S.Nonnegative (k X Z) :=
      (Measure.ae_prod_iff_ae_ae hposSet).mp hkNonnegative
    have hsym := SFLean.Full.W.RESID327.kernel_symmetry_of_heatPairings
      g j K a v t hk hpair
    have hcov := SFLean.Full.W.RESID327.kernel_covariance_of_heatPairings
      g j K a v t hk hpair
      (hsumPermutation g hp.1 r j W hr hj hW a v hfam t ht)
    refine ⟨f, hf, ?_, ?_⟩
    · exact hrep
    · intro π
      have htwist := SFLean.Full.W.RESID327.twisted_transpose g K hm π hsym (hcov π)
      filter_upwards [hrows, hrep, hrealRows, hposRows, htwist]
        with X hX hrepX hrealX hposX htwistX
      have hrowInv : reindexScalar g j π⁻¹ (f X) =ᵐ[μ]
          fun Z => k X (fun i => Z (π⁻¹ i)) := by
        exact (reindexScalar_ae g j π⁻¹ (f X)).trans
          ((reindex_measurePreserving g j π⁻¹).quasiMeasurePreserving.ae_eq_comp hrepX)
      have hprodEq : (fun Z : Config j =>
          ((K X Z * K Z (fun i => X (π i)) : ℝ) : ℂ)) =ᵐ[μ]
          (fun Z => inner ℂ (f X Z) (reindexScalar g j π⁻¹ (f X) Z)) := by
        filter_upwards [hrepX, hrowInv, htwistX] with Z hF hG hT
        rw [RCLike.inner_apply, hF, hG]
        have hTreal : K Z (THW079.permuteConfig π X) =
            K X (THW079.permuteConfig π⁻¹ Z) := by
          exact_mod_cast hT
        have hT' : K Z (fun i => X (π i)) =
            K X (fun i => Z (π⁻¹ i)) := by
          change K Z (THW079.permuteConfig π X) =
            K X (THW079.permuteConfig π⁻¹ Z)
          exact hTreal
        simp only [k, Complex.ofReal_mul, Complex.conj_ofReal]
        rw [← hT']
        ring
      have hcomplexIntegrable : Integrable (fun Z : Config j =>
          ((K X Z * K Z (fun i => X (π i)) : ℝ) : ℂ)) μ := by
        exact (L2.integrable_inner (f X) (reindexScalar g j π⁻¹ (f X))).congr
          hprodEq.symm
      have hrealIntegrable : Integrable
          (fun Z : Config j => K X Z * K Z (fun i => X (π i))) μ :=
        (Integrable.iff_ofReal).2 hcomplexIntegrable
      have hcomplexInner :
          (∫ Z : Config j, ((K X Z * K Z (fun i => X (π i)) : ℝ) : ℂ) ∂μ) =
            inner ℂ (f X) (reindexScalar g j π⁻¹ (f X)) := by
        rw [L2.inner_def]
        exact integral_congr_ae hprodEq
      have hsplit : splitKernel g h r j W p.T⁻¹ X (fun i => X (π i)) =
          (inner ℂ (f X) (reindexScalar g j π⁻¹ (f X))).re := by
        rw [splitKernel]
        calc
          ∫ Z, K X Z * K Z (fun i => X (π i)) ∂μ =
              ∫ Z, Complex.re
                ((K X Z * K Z (fun i => X (π i)) : ℝ) : ℂ) ∂μ := by
            apply integral_congr_ae
            exact Eventually.of_forall fun Z => by simp
          _ = (∫ Z, ((K X Z * K Z (fun i => X (π i)) : ℝ) : ℂ) ∂μ).re :=
            integral_re hcomplexIntegrable
          _ = (inner ℂ (f X) (reindexScalar g j π⁻¹ (f X))).re :=
            congrArg Complex.re hcomplexInner
      have hposInv : ∀ᵐ Z ∂μ,
          SFLean.Full.Contrib.RESID415S.Nonnegative
            (k X (fun i => Z (π⁻¹ i))) :=
        (reindex_measurePreserving g j π⁻¹).quasiMeasurePreserving.ae hposX
      have hprodNonnegative : ∀ᵐ Z ∂μ,
          0 ≤ K X Z * K Z (fun i => X (π i)) := by
        filter_upwards [hposX, hposInv, htwistX] with Z hA hB hT
        have hB' : SFLean.Full.Contrib.RESID415S.Nonnegative
            (k Z (fun i => X (π i))) := by
          have hTreal : K Z (THW079.permuteConfig π X) =
              K X (THW079.permuteConfig π⁻¹ Z) := by
            exact_mod_cast hT
          have hT' : k Z (fun i => X (π i)) =
              k X (fun i => Z (π⁻¹ i)) := by
            change (K Z (THW079.permuteConfig π X) : ℂ) =
              (K X (THW079.permuteConfig π⁻¹ Z) : ℂ)
            exact_mod_cast hTreal
          rw [hT']
          exact hB
        have hA' : 0 ≤ K X Z := by simpa [k] using hA.2
        have hB'' : 0 ≤ K Z (fun i => X (π i)) := by simpa [k] using hB'.2
        exact mul_nonneg hA' hB''
      have hsplitNonnegative :
          0 ≤ splitKernel g h r j W p.T⁻¹ X (fun i => X (π i)) := by
        rw [splitKernel]
        exact integral_nonneg_of_ae hprodNonnegative
      have hInv := inner_reindex_inverse_of_real g j (f X) hrealX π
      refine ⟨hrealIntegrable, ?_, ?_⟩
      · rw [hsplit, hInv]
      · rw [hInv, ← hsplit]
        exact hsplitNonnegative
  · let f : Config j → Scalar g j := fun _ => 0
    have hf : StronglyMeasurable f := stronglyMeasurable_const
    have hz := (hres.2 r j W hr hj hW).2.1 hne t ht
    refine ⟨f, hf, ?_, ?_⟩
    · filter_upwards [hz] with X hX
      filter_upwards [Lp.coeFn_zero ℂ 2 μ, hX] with Y hzero hY
      rw [hY]
      simpa [f] using hzero
    · intro π
      filter_upwards [hz] with X hX
      have hfirst : (fun Z : Config j => K X Z * K Z (fun i => X (π i))) =ᵐ[μ]
          0 := by
        filter_upwards [hX] with Z hZ
        simp [K, hZ]
      refine ⟨?_, ?_, ?_⟩
      · have hzeroInt : Integrable (fun _ : Config j => (0 : ℝ)) μ :=
          integrable_zero (Config j) ℝ μ
        exact hzeroInt.congr hfirst.symm
      · have hsplit0 : splitKernel g h r j W p.T⁻¹ X (fun i => X (π i)) = 0 := by
          rw [splitKernel]
          apply integral_eq_zero_of_ae
          simpa [K, r, t] using hfirst
        rw [hsplit0]
        simp [f]
      · simp [f]

end SFLean.Full.W.FRONT01
