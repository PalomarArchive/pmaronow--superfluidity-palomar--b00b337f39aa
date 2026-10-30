module

public import SFLean.Full.Contrib.CC01.Rot.Rows

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

def halfTime (t : Duration) : Duration := ⟨t.val / 2, half_pos t.property⟩

theorem spectral_half_square (hact : N19BoseEigenActionStatement) (hfk : MagneticFKStatement)
    (p : Problem) (hp : Valid p) (hne : p.domain.Nonempty) (hpi : PermutationInvariant p)
    (t : Duration) :
    (∫⁻ X, ∫⁻ Y, ENNReal.ofReal (‖symKernel p (halfTime t) X Y‖ ^ 2)
      ∂Operators.torusLaw p.N p.M ∂Operators.torusLaw p.N p.M) = symHeatSum p t.val := by
  letI := MGX119.torusLaw_finite p
  have hs := Operators.spectralJets_spec _ _ _ (eigenfamily p hp hne hpi)
  obtain ⟨e, he⟩ := HalfTrace.carrier_basis (Operators.physicalSpace (symFormDomain p))
    _ hs.2.2.1 hs.2.2.2.1
  have h := HalfTrace.kernelTrace (μ := Operators.torusLaw p.N p.M)
    (Operators.physicalSpace (symFormDomain p)) e (row p (halfTime t))
    (fun j => (Real.exp (-(halfTime t).val * (Operators.minmax Operators.scalar (symFormDomain p)
      (fun v => (magneticPair p v v).re) j).toReal) : ℂ))
    (row_memLp p hp (halfTime t)) (row_mem_carrier p hp hpi (halfTime t))
    (fun j => by simpa only [he] using row_coefficient hact hfk p hp hne hpi (halfTime t) j)
  simp only [row, norm_star] at h
  rw [h]
  unfold symHeatSum Operators.heatSum
  apply tsum_congr
  intro j
  rw [Operators.heatWeight, ite_eq_right (hs.1 j).2, ite_eq_right (hs.1 j).1]
  congr 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    pow_two, ← Real.exp_add]
  congr 1
  dsimp only [halfTime]
  ring

theorem diagonal_half_square (p : Problem) (hp : Valid p) (hpi : PermutationInvariant p)
    (t : Duration) (X : State p) :
    symKernel p t X X =
      ((∫ Y, ‖symKernel p (halfTime t) X Y‖ ^ 2 ∂Operators.torusLaw p.N p.M : ℝ) : ℂ) := by
  have htime : (⟨(halfTime t).val + (halfTime t).val,
      add_pos (halfTime t).property (halfTime t).property⟩ : Duration) = t := by
    apply Subtype.ext
    exact add_halves _
  by_cases hX : X ∈ p.domain
  · have h := (MGX069.N17SymmetricConvolutionStatement_holds
      MGX066.N17BridgeConvolutionStatement_holds MGX067.N17HermitianStatement_holds
      MGX068.N17PermutationStatement_holds bridgeAdd reversal kernelBound borel cell
      p hp hpi (halfTime t) (halfTime t) X X hX hX).2
    rw [htime] at h
    rw [h]
    calc
      _ = ∫ Y in p.domain, ((‖symKernel p (halfTime t) X Y‖ ^ 2 : ℝ) : ℂ)
          ∂Operators.torusLaw p.N p.M := by
        apply integral_congr_ae
        exact ae_of_all _ fun Y => by
          change symKernel p (halfTime t) X Y * symKernel p (halfTime t) Y X = _
          rw [symKernel_hermitian p hp hpi (halfTime t) X Y, Complex.star_def,
            Complex.mul_conj']
          push_cast
          rfl
      _ = ∫ Y, ((‖symKernel p (halfTime t) X Y‖ ^ 2 : ℝ) : ℂ)
          ∂Operators.torusLaw p.N p.M :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun Y hout => by
          rw [symKernel_zero_right p hpi _ X Y hout, norm_zero, zero_pow (by decide)]
          rfl
      _ = _ := integral_complex_ofReal
  · simp [MGX119.symKernel_zero_left p _ X _ hX]

theorem cell_trace (hact : N19BoseEigenActionStatement) (hfk : MagneticFKStatement)
    (p : Problem) (hp : Valid p) (hne : p.domain.Nonempty) (hpi : PermutationInvariant p)
    (t : Duration) :
    IntegrableOn (fun X => symKernel p t X X) p.domain (Operators.torusLaw p.N p.M) ∧
      ((symHeatSum p t.val).toReal : ℂ) =
        ∫ X in p.domain, symKernel p t X X ∂Operators.torusLaw p.N p.M := by
  letI := MGX119.torusLaw_finite p
  obtain ⟨C, hC0, hC⟩ := MGX120.symKernel_bound p hp t
  have hi : Integrable (fun X => symKernel p t X X) (Operators.torusLaw p.N p.M) :=
    (MemLp.of_bound (((symKernel_measurable p hp t).comp
      (measurable_id.prodMk measurable_id)).aestronglyMeasurable) C (ae_of_all _ fun X => hC X X)
      : MemLp _ 1 _).integrable le_rfl
  refine ⟨hi.integrableOn, ?_⟩
  have hset : (∫ X in p.domain, symKernel p t X X ∂Operators.torusLaw p.N p.M) =
      ∫ X, symKernel p t X X ∂Operators.torusLaw p.N p.M :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun X hout =>
      MGX119.symKernel_zero_left p t X X hout
  rw [hset]
  obtain ⟨B, _, hB⟩ := MGX120.symKernel_bound p hp (halfTime t)
  have hprod : Integrable (fun z : State p × State p =>
      ‖symKernel p (halfTime t) z.1 z.2‖ ^ 2)
      ((Operators.torusLaw p.N p.M).prod (Operators.torusLaw p.N p.M)) := by
    apply (integrable_const (B ^ 2)).mono'
      ((symKernel_measurable p hp (halfTime t)).norm.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB z.1 z.2) 2
  have hrow (X : State p) : Integrable (fun Y => ‖symKernel p (halfTime t) X Y‖ ^ 2)
      (Operators.torusLaw p.N p.M) := by
    apply (integrable_const (B ^ 2)).mono'
      ((((symKernel_measurable p hp (halfTime t)).comp
        (measurable_const.prodMk measurable_id)).norm.pow_const 2).aestronglyMeasurable)
    exact ae_of_all _ fun Y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB X Y) 2
  have he : ENNReal.ofReal
      (∫ X, ∫ Y, ‖symKernel p (halfTime t) X Y‖ ^ 2
        ∂Operators.torusLaw p.N p.M ∂Operators.torusLaw p.N p.M) = symHeatSum p t.val := by
    rw [ofReal_integral_eq_lintegral_ofReal hprod.integral_prod_left
      (ae_of_all _ fun X => integral_nonneg fun Y => sq_nonneg _)]
    simp_rw [ofReal_integral_eq_lintegral_ofReal (hrow _) (ae_of_all _ fun Y => sq_nonneg _)]
    exact spectral_half_square hact hfk p hp hne hpi t
  rw [← he, ENNReal.toReal_ofReal (integral_nonneg fun X => integral_nonneg fun Y => sq_nonneg _)]
  simp_rw [diagonal_half_square p hp hpi t]
  exact integral_complex_ofReal.symm

end SFLean.Full.Contrib.CC01.Rot
