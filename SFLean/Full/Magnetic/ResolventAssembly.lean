module

public import SFLean.Full.Magnetic.FKTargets
public import OAI.Analysis.HardSphere.Operators.SemigroupLaplaceCommute

@[expose] public section

/-! N15: resolvent uniqueness is a proved inference, using the vendored theorem. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic

theorem shift_nonnegative (p : Problem) (hp : Valid p) : 0 ≤ shift p := by
  have hb : 0 ≤ p.bound := hp.2.2.2.2.1
  unfold shift
  positivity

theorem bound_le_shift (p : Problem) : p.bound ≤ shift p := by
  unfold shift
  have h : 0 ≤ (p.N : ℝ) * ‖p.field‖^2 * p.radius^2 / 4 := by positivity
  linarith

theorem shiftedSemigroup : N11ShiftedSemigroupStatement := by
  intro hadd p hp s t hs ht
  apply ContinuousLinearMap.ext
  intro f
  simp only [shiftedTransition, max_eq_right hs, max_eq_right ht,
    max_eq_right (add_nonneg hs ht), smul_apply,
    ContinuousLinearMap.comp_apply, map_smul, smul_smul]
  rw [hadd p hp s t hs ht]
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

theorem shiftedAdjoint : N11ShiftedAdjointStatement := by
  intro hadj p hp t
  change IsSelfAdjoint ((Real.exp (-shift p * max 0 t) : ℂ) • transition p t)
  exact IsSelfAdjoint.smul (show IsSelfAdjoint ((Real.exp (-shift p * max 0 t) : ℝ) : ℂ) from
    isSelfAdjoint_iff.mpr (Complex.conj_ofReal _)) (hadj p hp t)

theorem shiftedContraction : N11ContractionStatement := by
  intro h8 p hp t ht f
  have hA := (h8 p hp t ht).2
  have hprod : Real.exp (-shift p*t) * Real.exp (p.bound*t) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [bound_le_shift p]
  calc
    ‖shiftedTransition p t f‖ = Real.exp (-shift p*t) * ‖transition p t f‖ := by
      rw [shiftedTransition, smul_apply, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), max_eq_right ht]
    _ ≤ Real.exp (-shift p*t) * (Real.exp (p.bound*t) * ‖f‖) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact (transition p t).le_opNorm f |>.trans
        (mul_le_mul_of_nonneg_right hA (norm_nonneg f))
    _ ≤ ‖f‖ := by nlinarith [norm_nonneg f, mul_le_mul_of_nonneg_right hprod (norm_nonneg f)]

theorem assemble_semigroup (h8 : N8ConstructionStatement) (h4 : N4FreeAdditivityStatement)
    (h5 : N5ReversalStatement) (h7 : N7FreeMomentStatement)
    (h9 : N9SemigroupStatement) (h10 : N10SelfAdjointStatement)
    (h11 : N11ContinuityStatement) : ∀ p, Valid p → SemigroupPackage p := by
  intro p hp
  exact ⟨shiftedSemigroup (h9 h8 h4) p hp, h11 h8 h7 p hp,
    shiftedContraction h8 p hp, shiftedAdjoint (h10 h8 h5) p hp⟩

theorem resolventUniqueness : N15UniquenessStatement := by
  intro p hp hR he t ht
  rcases subsingleton_or_nontrivial (Hilbert p) with h | h
  · exact Subsingleton.elim _ _
  exact OAI.HardSphere.semigroup_eq_heat (shiftedTransition p) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    (resolvent p) hR.1 hR.2.1 (fun f => by
      change laplace p f = resolvent p f
      exact he f) ht

theorem laplaceIntegrable : N13LaplaceIntegrableStatement := by
  intro p hp f
  exact OAI.HardSphere.laplaceIntegrand_integrable (shiftedTransition p) hp.2.1 hp.2.2.1 f 0

theorem undoShift (p : Problem) (t : ℝ) (ht : 0 < t)
    (h : shiftedTransition p t = realCfc (heatScalar t) (resolvent p)) :
    transition p t = formHeat p t := by
  have hc : (Real.exp (shift p*t) : ℂ) * (Real.exp (-shift p*t) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have hz : shift p*t + -shift p*t = 0 := by ring
    rw [hz]
    simp
  calc
    transition p t = (Real.exp (shift p*t) : ℂ) • shiftedTransition p t := by
      simp only [shiftedTransition, max_eq_right ht.le, smul_smul, hc, one_smul]
    _ = formHeat p t := congrArg (fun A => (Real.exp (shift p*t) : ℂ) • A) h

theorem assemble_regularFK (hsem : ∀ p, Valid p → SemigroupPackage p)
    (hres : N14ResolventStatement) (hid : N15ResolventIdentityStatement) : RegularFKStatement := by
  intro p hp t ht
  exact undoShift p t ht (resolventUniqueness p (hsem p hp.1) (hres p hp.1) (hid p hp) t ht)

theorem assemble_G1a (h8 : N8ConstructionStatement)
    (hsem : ∀ p, Valid p → SemigroupPackage p) : G1aStatement := by
  intro p hp _ _
  exact ⟨h8 p hp, hsem p hp⟩

theorem assemble_G1b (hres : N14ResolventStatement) (hgen : N12GeneratorStatement)
    (hgraph : N13GraphStatement) (hfk : RegularFKStatement) : G1bStatement := by
  intro p hp _ hV
  have hreg : Regular p := ⟨hp, by rw [hV]; exact continuous_const⟩
  exact ⟨hres p hp, hgen p hreg, hgraph p hreg, hfk p hreg⟩

theorem assemble_G1 (h : G1bStatement) : G1Statement := by
  intro p hp hN hV
  exact (h p hp hN hV).2.2.2

end SFLean.Full.Magnetic
