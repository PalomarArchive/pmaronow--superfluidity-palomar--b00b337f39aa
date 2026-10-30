module

public import SFLean.Full.Magnetic.SemigroupNodes
public import OAI.Analysis.HardSphere.Geometry.ConfigurationPath

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX103
open SFLean.Full.Magnetic SFLean.Full.Defs

theorem bounded_pairing (p : Problem) (t : ℝ)
    (he : ∀ s : Paths.Time, MeasurePreserving (fun x : Path p => x s)
      (freeLaw p t) (Operators.torusLaw p.N p.M))
    (hm : Measurable (multiplier p t))
    (hb : ∀ x, ‖multiplier p t x‖ ≤ Real.exp (p.bound * t)) :
    ∃ A, TransitionSpec p t A := by
  have htop : MemLp (multiplier p t) ∞ (freeLaw p t) :=
    memLp_top_of_bound hm.aestronglyMeasurable _ (Eventually.of_forall hb)
  let E : Paths.Time → Hilbert p →ₗᵢ[ℂ] Lp ℂ 2 (freeLaw p t) := fun s =>
    Lp.compMeasurePreservingₗᵢ ℂ (fun x : Path p => x s) (he s)
  let M := OAI.L2Multiplier.clm (multiplier p t) htop
  let A := (E Paths.zeroTime).toContinuousLinearMap.adjoint ∘L
    (M ∘L (E Paths.oneTime).toContinuousLinearMap)
  have hE (s : Paths.Time) (f : Hilbert p) :
      E s f =ᵐ[freeLaw p t] fun x => f (x s) :=
    Lp.coeFn_compMeasurePreserving f (he s)
  have hM : ‖M‖ ≤ Real.exp (p.bound * t) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    intro u
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [OAI.L2Multiplier.coe_clm (multiplier p t) htop u] with x hx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  refine ⟨A, ?_, ?_⟩
  · intro f g
    have hi := (Lp.memLp (E Paths.zeroTime f)).star.integrable_mul
      (Lp.memLp (M (E Paths.oneTime g)))
    have ha : (fun x => star (E Paths.zeroTime f x) * M (E Paths.oneTime g) x)
        =ᵐ[freeLaw p t] pathPairing p t f g := by
      filter_upwards [hE Paths.zeroTime f, hE Paths.oneTime g,
        OAI.L2Multiplier.coe_clm (multiplier p t) htop (E Paths.oneTime g)]
        with x hf hg hx
      change M (E Paths.oneTime g) x = _ at hx
      simp only [pathPairing]
      rw [hf, hx, hg, mul_assoc]
    refine ⟨hi.congr ha, ?_⟩
    change inner ℂ f ((E Paths.zeroTime).toContinuousLinearMap.adjoint
      (M (E Paths.oneTime g))) = _
    rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [RCLike.inner_apply, mul_comm]
    exact hx
  · calc
      ‖A‖ ≤ ‖(E Paths.zeroTime).toContinuousLinearMap.adjoint‖ *
          (‖M‖ * ‖(E Paths.oneTime).toContinuousLinearMap‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _))
      _ ≤ 1 * (Real.exp (p.bound * t) * 1) := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
          (mul_le_mul hM (LinearIsometry.norm_toContinuousLinearMap_le _)
            (norm_nonneg _) (Real.exp_pos _).le) (by positivity) zero_le_one
      _ = Real.exp (p.bound * t) := by ring

theorem N8BoundedPairingStatement_holds :
    SFLean.Full.Magnetic.N8BoundedPairingStatement := by
  intro hmarg hmult h2 h1 hcell p hp t ht
  exact bounded_pairing p t (hmarg h2 p t ht)
    (hmult h1 hcell p hp t ht).1 (hmult h1 hcell p hp t ht).2.1

end SFLean.Full.W.MGX103
