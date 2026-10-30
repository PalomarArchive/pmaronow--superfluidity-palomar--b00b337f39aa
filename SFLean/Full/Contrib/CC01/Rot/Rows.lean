module

public import SFLean.Full.Contrib.CC01.Rot.Inputs
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval
public import SFLean.W.MGX119.Density
public import SFLean.W.MGX119.KernelSupport
public import SFLean.W.MGX120.KernelBound
public import SFLean.W.MGX071.KernelL2

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

attribute [local irreducible] kernel symKernel

theorem symKernel_measurable (p : Problem) (hp : Valid p) (t : Duration) :
    Measurable (fun z : State p × State p => symKernel p t z.1 z.2) := by
  have hterm (σ : Equiv.Perm (Fin p.N)) :
      Measurable (fun z : State p × State p => kernel p t z.1 (fun i => z.2 (σ i))) := by
    have hm : Measurable (fun z : State p × State p => (z.1, fun i => z.2 (σ i))) :=
      measurable_fst.prodMk (Measurable.of_eval fun i =>
        (measurable_pi_apply (σ i)).comp measurable_snd)
    exact ((kernelBound borel cell p hp t).1).comp hm
  unfold symKernel
  exact (Finset.measurable_sum Finset.univ (fun σ _ => hterm σ)).const_mul
    ((p.N.factorial : ℂ)⁻¹)

theorem symKernel_right_permute (p : Problem) (t : Duration) (X Y : State p)
    (τ : Equiv.Perm (Fin p.N)) :
    symKernel p t X (fun i => Y (τ i)) = symKernel p t X Y := by
  unfold symKernel
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ => kernel p t X (fun i => Y (σ i)))

theorem symKernel_zero_right (p : Problem) (hpi : PermutationInvariant p)
    (t : Duration) (X Y : State p) (hY : Y ∉ p.domain) : symKernel p t X Y = 0 := by
  have hout (σ : Equiv.Perm (Fin p.N)) : (fun i => Y (σ i)) ∉ p.domain :=
    fun h => hY ((hpi.1 σ Y).mpr h)
  simp [symKernel, MGX071.kernel_zero_right p t X _ (hout _)]

theorem symKernel_hermitian (p : Problem) (hp : Valid p) (hpi : PermutationInvariant p)
    (t : Duration) (X Y : State p) : symKernel p t Y X = star (symKernel p t X Y) := by
  by_cases hX : X ∈ p.domain
  · by_cases hY : Y ∈ p.domain
    · have ht (σ : Equiv.Perm (Fin p.N)) :
          kernel p t Y (fun i => X (σ i)) =
            star (kernel p t X (fun i => Y (σ.symm i))) := by
        rw [MGX069.kernel_permute_right hp hpi MGX068.N17PermutationStatement_holds
          t σ Y X hY hX]
        exact MGX067.N17HermitianStatement_holds reversal p hp t X
          (fun i => Y (σ.symm i)) hX ((hpi.1 σ.symm Y).mp hY)
      simp only [symKernel, ht, star_mul', star_sum]
      rw [show star ((p.N.factorial : ℂ)⁻¹) = (p.N.factorial : ℂ)⁻¹ by simp]
      congr 1
      exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin p.N)))
        (fun σ => star (kernel p t X (fun i => Y (σ i))))
    · rw [MGX119.symKernel_zero_left p t Y X hY,
        symKernel_zero_right p hpi t X Y hY, star_zero]
  · rw [symKernel_zero_right p hpi t Y X hX,
      MGX119.symKernel_zero_left p t X Y hX, star_zero]

def row (p : Problem) (t : Duration) (X Y : State p) : ℂ := star (symKernel p t X Y)

theorem row_memLp (p : Problem) (hp : Valid p) (t : Duration) (X : State p) :
    MemLp (row p t X) 2 (Operators.torusLaw p.N p.M) := by
  letI := MGX119.torusLaw_finite p
  obtain ⟨C, _, hC⟩ := MGX120.symKernel_bound p hp t
  exact (MemLp.of_bound (((symKernel_measurable p hp t).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable) C
    (ae_of_all _ fun Y => hC X Y) :
      MemLp (symKernel p t X) 2 (Operators.torusLaw p.N p.M)).star

theorem row_mem_carrier (p : Problem) (hp : Valid p) (hpi : PermutationInvariant p)
    (t : Duration) (X : State p) :
    (row_memLp p hp t X).toLp (row p t X) ∈ Operators.physicalSpace (symFormDomain p) := by
  rw [MGX119.physicalSpace_eq_supportedSymmetric p hp.2.1 hpi,
    MGX119.mem_supportedSymmetric]
  constructor
  · filter_upwards [(row_memLp p hp t X).coeFn_toLp] with Y hY
    intro hout
    rw [hY, row, symKernel_zero_right p hpi t X Y hout, star_zero]
  · intro σ
    filter_upwards [(row_memLp p hp t X).coeFn_toLp,
      (MGX119.permute_preserving p σ).quasiMeasurePreserving.ae_eq_comp
        (row_memLp p hp t X).coeFn_toLp] with Y hY hσ
    exact hσ.trans ((congrArg star (symKernel_right_permute p t X Y σ)).trans hY.symm)

theorem row_coefficient (hact : N19BoseEigenActionStatement) (hfk : MagneticFKStatement)
    (p : Problem) (hp : Valid p) (hne : p.domain.Nonempty) (hpi : PermutationInvariant p)
    (t : Duration) (j : ℕ) :
    let u := Operators.spectralJets (symFormDomain p)
      (fun v => (magneticPair p v v).re) (magneticPair p)
    ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      inner ℂ ((row_memLp p hp t X).toLp (row p t X)) (Operators.scalar (u j)) =
        (Real.exp (-t.val * (Operators.minmax Operators.scalar (symFormDomain p)
          (fun v => (magneticPair p v v).re) j).toReal) : ℂ) * Operators.scalar (u j) X := by
  intro u
  let w : ℂ := Real.exp (-t.val * (Operators.minmax Operators.scalar (symFormDomain p)
    (fun v => (magneticPair p v v).re) j).toReal)
  have he := hact hfk eigenfamily p hp hne hpi t (symmetricFamily p hp hpi t) j
  have hc := Lp.coeFn_smul w (Operators.scalar (u j))
  filter_upwards [(symmetricFamily p hp hpi t (Operators.scalar (u j))).2, hc] with X hX hw
  rw [← he] at hw
  rw [L2.inner_def]
  calc
    _ = ∫ Y, symKernel p t X Y * Operators.scalar (u j) Y ∂Operators.torusLaw p.N p.M := by
      apply integral_congr_ae
      filter_upwards [(row_memLp p hp t X).coeFn_toLp] with Y hY
      simp only [hY, row, RCLike.inner_apply, starRingEnd_apply, star_star]
      ring
    _ = ∫ Y in p.domain, symKernel p t X Y * Operators.scalar (u j) Y
        ∂Operators.torusLaw p.N p.M :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun Y hout => by
        rw [symKernel_zero_right p hpi t X Y hout, zero_mul]).symm
    _ = _ := hX.symm.trans hw

end SFLean.Full.Contrib.CC01.Rot
