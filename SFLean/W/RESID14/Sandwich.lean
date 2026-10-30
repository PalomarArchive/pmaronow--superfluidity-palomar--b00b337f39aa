module

public import SFLean.W.THX002.KernelPair
public import SFLean.W.ENW025.Trace

@[expose] public section

noncomputable section
open MeasureTheory Set InnerProductSpace
open scoped ENNReal Topology BigOperators ComplexOrder

namespace SFLean.Full.W.RESID14
open SFLean.Full.Thermal.Energy SFLean.Full.Entropy

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def sandwich {g : Geometry} {J : ℕ} (B : Scalar g J →L[ℂ] F) (σ : State g J) :
    F →L[ℂ] F := B ∘L THX002.stateOperator σ ∘L B.adjoint

theorem sandwich_pair {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) (B : Scalar g J →L[ℂ] F) (u v : F) :
    inner ℂ u (sandwich B σ v) =
      ∑' k, (σ.weight k : ℂ) * inner ℂ u (B (σ.vector k).1) *
        inner ℂ (B (σ.vector k).1) v := by
  change inner ℂ u (B (THX002.stateOperator σ (B.adjoint v))) = _
  rw [← ContinuousLinearMap.adjoint_inner_left, THX002.stateOperator_pair hσ]
  apply tsum_congr
  intro k
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

theorem sandwich_positive {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) (B : Scalar g J →L[ℂ] F) :
    (sandwich B σ).IsPositive :=
  (THX002.stateOperator_density hσ (OAI.HardSphere.Density.basis _)).1.conj_adjoint B

theorem sandwich_eq_of_vectors {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) (B C : Scalar g J →L[ℂ] F)
    (he : ∀ k, 0 < σ.weight k → B (σ.vector k).1 = C (σ.vector k).1) :
    sandwich B σ = sandwich C σ := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [sandwich_pair hσ, sandwich_pair hσ]
  apply tsum_congr
  intro k
  by_cases hk : 0 < σ.weight k
  · rw [he k hk]
  · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hk) (hσ.1 k)
    simp [hz]

theorem sandwich_diagonal {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) (B : Scalar g J →L[ℂ] F) (u : F) :
    (inner ℂ u (sandwich B σ u)).re =
      ∑' k, σ.weight k * ‖inner ℂ u (B (σ.vector k).1)‖ ^ 2 := by
  change (inner ℂ u (B (THX002.stateOperator σ (B.adjoint u)))).re = _
  rw [← ContinuousLinearMap.adjoint_inner_left]
  have hh := THW009.weightedRank_diagonal_hasSum σ.weight (fun k => (σ.vector k).1)
    (THX002.stateOperator_summable hσ) (B.adjoint u)
  simpa only [THX002.stateOperator, ContinuousLinearMap.adjoint_inner_left] using hh.tsum_eq.symm

theorem sandwich_trace {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) (B : Scalar g J →L[ℂ] F)
    {w : ℝ} (hw : HasSum (fun k => σ.weight k * ‖B (σ.vector k).1‖ ^ 2) w)
    {A : Type*} (a : HilbertBasis A ℂ F) :
    HasSum (diagonal a (sandwich B σ)) w := by
  have hrow (k : ℕ) : HasSum
      (fun i => σ.weight k * ‖inner ℂ (a i) (B (σ.vector k).1)‖ ^ 2)
      (σ.weight k * ‖B (σ.vector k).1‖ ^ 2) :=
    (OAI.HardSphere.Density.parseval a (B (σ.vector k).1)).mul_left _
  have hs : Summable (fun z : ℕ × A =>
      σ.weight z.1 * ‖inner ℂ (a z.2) (B (σ.vector z.1).1)‖ ^ 2) := by
    apply (summable_prod_of_nonneg (fun z => mul_nonneg (hσ.1 _) (sq_nonneg _))).mpr
    exact ⟨fun k => (hrow k).summable, by simpa only [(hrow _).tsum_eq] using hw.summable⟩
  have ht : (∑' i, ∑' k, σ.weight k * ‖inner ℂ (a i) (B (σ.vector k).1)‖ ^ 2) = w :=
    hs.tsum_comm.trans (by simpa only [(hrow _).tsum_eq] using hw.tsum_eq)
  have hd := hs.prod_symm.prod.hasSum
  change HasSum (fun i => ∑' k, σ.weight k * ‖inner ℂ (a i) (B (σ.vector k).1)‖ ^ 2)
    (∑' i, ∑' k, σ.weight k * ‖inner ℂ (a i) (B (σ.vector k).1)‖ ^ 2) at hd
  rw [ht] at hd
  exact hd.congr_fun (fun i => sandwich_diagonal hσ B (a i))

theorem normalized_sandwich_density {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) (B : Scalar g J →L[ℂ] F)
    {w : ℝ} (hw : HasSum (fun k => σ.weight k * ‖B (σ.vector k).1‖ ^ 2) w)
    (hpos : 0 < w) {A : Type*} (a : HilbertBasis A ℂ F) :
    Density a (w⁻¹ • sandwich B σ) := by
  refine ⟨?_, ?_⟩
  · rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact (sandwich_positive hσ B).smul_of_nonneg (by simpa using inv_nonneg.mpr hpos.le)
  · rw [show Entropy.diagonal a (w⁻¹ • sandwich B σ) =
        fun i => w⁻¹ * Entropy.diagonal a (sandwich B σ) i from
      funext (ENW025.diagonal_real_smul a (sandwich B σ) w⁻¹)]
    simpa only [inv_mul_cancel₀ hpos.ne'] using
      (sandwich_trace hσ B hw a).mul_left w⁻¹

end SFLean.Full.W.RESID14
