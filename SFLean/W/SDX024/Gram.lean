module

public import SFLean.Full.Thermal.Sandwich.Gram
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators Topology ComplexOrder

namespace SFLean.Full.W.SDX024

open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem FormDomainPairSummabilityStatement_holds (K : Hamiltonian H I) :
    SFLean.Full.Thermal.Sandwich.FormDomainPairSummabilityStatement K := by
  intro _ f hf g hg
  have hf' : Summable (fun i => |K.energy i| * ‖inner ℂ (K.basis i) f‖ ^ 2) := hf
  have hg' : Summable (fun i => |K.energy i| * ‖inner ℂ (K.basis i) g‖ ^ 2) := hg
  apply (hf'.add hg').of_norm_bounded
  intro i
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  have h : ‖inner ℂ (K.basis i) f‖ * ‖inner ℂ (K.basis i) g‖ ≤
      ‖inner ℂ (K.basis i) f‖ ^ 2 + ‖inner ℂ (K.basis i) g‖ ^ 2 := by
    nlinarith [sq_nonneg (‖inner ℂ (K.basis i) f‖ - ‖inner ℂ (K.basis i) g‖)]
  simpa only [mul_add, mul_assoc] using mul_le_mul_of_nonneg_left h (abs_nonneg (K.energy i))

theorem GramLogContinuityStatement_holds (S : SandwichData H I) :
    SFLean.Full.Thermal.Sandwich.GramLogContinuityStatement S := by
  intro hpos _ hcont hinj k v hv
  have hG : ContinuousOn (fun s => gram (fun i => evolution S s (v i))) (Icc 0 S.time) := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (hcont (v i)).inner (hcont (v j))
  have hd : ContinuousOn (fun s => (gram (fun i => evolution S s (v i))).det.re)
      (Icc 0 S.time) := by
    exact Complex.continuous_re.comp_continuousOn
      (continuous_id.matrix_det.comp_continuousOn hG)
  apply hd.log
  intro s hs
  have hw : LinearIndependent ℂ (fun i => evolution S s (v i)) :=
    hv.map' (evolution S s).toLinearMap (LinearMap.ker_eq_bot.mpr (hinj s hs))
  exact (Complex.pos_iff.mp (hpos k _ hw).det_pos).1.ne'

theorem GramEndpointStatement_holds (S : SandwichData H I) :
    SFLean.Full.Thermal.Sandwich.GramEndpointStatement S := by
  intro hzero hend k v x hv hx heig
  have hgram : gram v = 1 := by
    ext i j
    exact (orthonormal_iff_ite.mp hv) i j
  have hdiag : gram (fun i => (x i : ℂ) • v i) =
      Matrix.diagonal (fun i => (x i : ℂ) ^ 2) := by
    ext i j
    simp only [gram, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      orthonormal_iff_ite.mp hv, Matrix.diagonal_apply]
    split_ifs with hij
    · subst j; ring
    · simp
  constructor
  · simp [gramLog, hzero, hgram]
  · simp only [gramLog, hend, heig, hdiag, Matrix.det_diagonal]
    have hreal : (∏ i, (x i : ℂ) ^ 2) = ((∏ i, x i ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hreal, Complex.ofReal_re, Real.log_prod (fun i _ => pow_ne_zero 2 (hx i).ne')]
    simp only [Real.log_pow, Nat.cast_ofNat, Finset.mul_sum]

end SFLean.Full.W.SDX024
