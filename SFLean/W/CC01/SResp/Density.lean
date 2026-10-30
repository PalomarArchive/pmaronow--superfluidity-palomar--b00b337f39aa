module

public import SFLean.W.CC01.CDT.SpectralTrace
public import SFLean.W.MGX125.Expansion
public import SFLean.W.MGX122.ContainerSpectrum
public import SFLean.W.MGX031.Spectrum

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.SResp
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Magnetic hiding R3

theorem survival_eq (g : Gas) :
    Paths.containerSurvives g.N Fix2.OP.unitLength g.exclusion (container g) =
      Paths.containerSurvives g.N g.L g.exclusion g.shape := by
  simp [Paths.containerSurvives, Paths.containerAllowed, Paths.dilatedContainer,
    Fix2.OP.unitLength, one_smul, container, dilate]

theorem kernel_eq (g : Gas) (hg : ValidGas g) (t : Paths.Duration)
    (X Y : Paths.Start g.N) :
    Fix2.OP.containerKernel g.N (container g) g.exclusion t.val
      (startAmbient X) (startAmbient Y) = containerSymKernel g 0 0 false t X Y := by
  rw [MGX125.containerSymKernel_zero g hg]
  simp only [Fix2.OP.containerKernel, dite_eq_left t.property, Fix2.OP.containerKernelMass,
    MGX125.kernelMass, survival_eq]
  rfl

theorem row_eq (g : Gas) (hg : ValidGas g) (t : Paths.Duration) (X : Paths.Start g.N) :
    MGX125.kernelRow g hg t X =
      (CDT.row_memLp g.N (container g) g.exclusion (MGX031.container_open hg)
        (MGX031.container_bounded hg) t.val t.property (startAmbient X)).toLp
          (Fix2.OP.containerKernel g.N (container g) g.exclusion t.val (startAmbient X)) := by
  apply Lp.ext
  filter_upwards [
    (MGX125.ambient_row_memLp g hg t X).coeFn_toLp,
    (CDT.row_memLp g.N (container g) g.exclusion (MGX031.container_open hg)
      (MGX031.container_bounded hg) t.val t.property (startAmbient X)).coeFn_toLp]
    with Y hY hY'
  change MGX125.kernelRow g hg t X Y = _ at hY
  rw [hY, hY', ← kernel_eq g hg t X (ambientStart Y), MGX125.startAmbient_ambientStart]

theorem carrier_parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Submodule ℂ H) [CompleteSpace S] (v : ℕ → H) (hv : Orthonormal ℂ v)
    (hs : (Submodule.span ℂ (range v)).topologicalClosure = S)
    (x : H) (hx : x ∈ S) : (∑' k, ‖inner ℂ x (v k)‖ ^ 2) = ‖x‖ ^ 2 := by
  obtain ⟨e, he⟩ := Contrib.CC01.HalfTrace.carrier_basis S v hv hs
  have h : HasSum (fun k => ‖inner ℂ (e k) (⟨x, hx⟩ : S)‖ ^ 2) (‖x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, HilbertBasis.repr_apply_apply,
      Real.rpow_two, e.repr.norm_map, Submodule.coe_norm] using
      lp.hasSum_norm (p := 2) (by norm_num) (e.repr ⟨x, hx⟩)
  rw [← h.tsum_eq]
  apply tsum_congr
  intro k
  change ‖inner ℂ x (v k)‖ ^ 2 = ‖inner ℂ (e k : H) x‖ ^ 2
  rw [he, norm_inner_symm]

/-- The pairing trace input identifies the diagonal density, including bounded insertions. -/
theorem diagonal_density (hfk : Fix2.OP.ContainerHeatKernelStatementV2)
    (g : Gas) (hg : ValidGas g) :
    (fun X => (containerSymKernel g 0 0 false (beta g) X X).re)
      =ᵐ[Paths.configurationLebesgue g.N] fun X => MGX125.spectralDensity g (startAmbient X) := by
  have hN : 0 < g.N := by have := hg.1; omega
  have hs := (MGX122.N19ContainerSpectrumStatement_holds g hg).1
  have hcoeff (k : ℕ) : ∀ᵐ X ∂Paths.configurationLebesgue g.N,
      inner ℂ (MGX125.kernelRow g hg (Paths.halfDuration (beta g)) X)
        (MGX125.eigenvector g k) =
      (MGX125.heatCoefficient g (Paths.halfDuration (beta g)) k : ℂ) *
        MGX125.eigenvector g k (startAmbient X) := by
    have h := CDT.spectral_row_coefficient (CDT.eigenfunctions_of_heatKernel hfk)
      g.N hN (container g) g.exclusion (MGX031.container_open hg)
      (MGX031.container_bounded hg) hg.2.1 (MGX031.container_nonempty hg)
      (Paths.halfDuration (beta g)).val (Paths.halfDuration (beta g)).property k
    have h' := (MGX125.startAmbient_preserving g.N).quasiMeasurePreserving.ae_eq_comp h
    filter_upwards [h'] with X hX
    rw [row_eq]
    exact hX
  filter_upwards [ae_all_iff.mpr hcoeff] with X hX
  let t := Paths.halfDuration (beta g)
  have hm : MGX125.kernelRow g hg t X ∈ containerSpace g.N (container g) g.exclusion := by
    rw [row_eq]
    exact CDT.row_mem_space _ _ _ (MGX031.container_open hg) (MGX031.container_bounded hg)
      t.val t.property _
  calc
    _ = ‖MGX125.kernelRow g hg t X‖ ^ 2 := by
      rw [MGX125.kernelRow_norm_sq, MGX125.half_add]
    _ = ∑' k, ‖inner ℂ (MGX125.kernelRow g hg t X) (MGX125.eigenvector g k)‖ ^ 2 :=
      (carrier_parseval _ _ hs.2.2.1 hs.2.2.2.1 _ hm).symm
    _ = _ := by
      unfold MGX125.spectralDensity
      apply tsum_congr
      intro k
      rw [hX k, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ MGX125.heatCoefficient g t k from Real.exp_nonneg _),
        mul_pow, MGX125.halfCoefficient_sq]
      rfl

theorem multiplication_trace (hfk : Fix2.OP.ContainerHeatKernelStatementV2) :
    N18MultiplicationTraceStatement := by
  classical
  intro g hg b hb hbound _hperm
  have hspectrum := MGX122.N19ContainerSpectrumStatement_holds
  have hdiag := diagonal_density hfk g hg
  have hz := (hspectrum g hg).2.1
  have hsum := MGX125.spectralTerms_summable hspectrum g hg b hb hbound
  refine ⟨MGX125.weighted_diagonal_integrable g hg b hb hbound (beta g), ?_⟩
  have he : (∫ X in Paths.containerAllowed g.N g.L g.exclusion g.shape,
      b (startAmbient X) * (containerSymKernel g 0 0 false (beta g) X X).re
        ∂Paths.configurationLebesgue g.N) = ∑' k, spectralTerms g b k := by
    calc
      _ = ∫ X, b (startAmbient X) * MGX125.spectralDensity g (startAmbient X)
          ∂Paths.configurationLebesgue g.N := by
        rw [← integral_indicator (MGX125.allowed_measurable g hg)]
        apply integral_congr_ae
        filter_upwards [hdiag] with X hX
        by_cases hD : X ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape
        · rw [Set.indicator_of_mem hD, hX]
        · rw [Set.indicator_of_notMem hD, ← hX, MGX125.containerSymKernel_zero g hg,
            MGX125.kernelMass_zero_outside g (beta g) X X hD]
          simp
      _ = ∫ X, b X * MGX125.spectralDensity g X ∂ambientLaw g.N :=
        (MGX125.startAmbient_preserving g.N).integral_comp
          (MGX125.startEquiv g.N).measurableEmbedding
          (fun X : Ambient g.N => b X * MGX125.spectralDensity g X)
      _ = _ := (MGX125.weighted_spectral_density hspectrum g hg b hb hbound).2
  rw [he, (hspectrum g hg).2.2.1]
  unfold gibbsExpectation
  change (∑' k, spectralTerms g b k) = (kineticPartition g).toReal *
    (if kineticPartition g ≠ 0 ∧ kineticPartition g ≠ ⊤ ∧ Summable (spectralTerms g b)
      then (∑' k, spectralTerms g b k) / (kineticPartition g).toReal else 0)
  rw [ite_eq_left ⟨hz.1, hz.2, hsum⟩]
  field_simp [ENNReal.toReal_ne_zero.mpr hz]

end SFLean.Full.W.CC01.SResp
