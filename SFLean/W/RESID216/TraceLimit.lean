module

public import SFLean.W.RESID216.WeakLimit
public import SFLean.W.RESID216.Cutoff

@[expose] public section

noncomputable section
open Filter ContinuousLinearMap
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID216
open SFLean.Full.Entropy SFLean.Full.W.ENW014

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem traceDistance_tendsto_of_coefficients (a : HilbertBasis ℕ ℂ E)
    {T : ℕ → E →L[ℂ] E} {S : E →L[ℂ] E}
    (hT : ∀ n, Density a (T n)) (hS : Density a S)
    (hc : ∀ i k, Tendsto (fun n => inner ℂ (a i) (T n (a k))) atTop
      (𝓝 (inner ℂ (a i) (S (a k))))) :
    Tendsto (fun n => traceDistance a (T n) S) atTop (𝓝 0) := by
  have hd (i : ℕ) : Tendsto (fun n => diagonal a (T n) i) atTop
      (𝓝 (diagonal a S i)) := (Complex.continuous_re.tendsto _).comp (hc i i)
  have hm (m : ℕ) : Tendsto (fun n => lostMass a (T n) m) atTop
      (𝓝 (lostMass a S m)) := by
    unfold lostMass
    exact tendsto_const_nhds.sub (tendsto_finsetSum _ (fun i _ => hd i.val))
  have he (m : ℕ) : Tendsto (fun n => blockDifference a (T n) S m) atTop (𝓝 0) := by
    have hcoeff (i k : ℕ) : Tendsto (fun n => ‖inner ℂ (a i) ((T n - S) (a k))‖)
        atTop (𝓝 0) := by
      simpa only [sub_apply, inner_sub_right, sub_self, norm_zero] using
        ((hc i k).sub_const (inner ℂ (a i) (S (a k)))).norm
    have hsum : Tendsto (fun n => ∑ i : Fin m, ∑ k : Fin m,
        ‖inner ℂ (a i.val) ((T n-S) (a k.val))‖) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.univ : Finset (Fin m))
        (fun i _ => tendsto_finsetSum (Finset.univ : Finset (Fin m))
          (fun k _ => hcoeff i.val k.val))
    have hmass : Tendsto (fun n => |lostMass a (T n) m - lostMass a S m|)
        atTop (𝓝 0) := by
      simpa using ((hm m).sub_const (lostMass a S m)).abs
    simpa only [blockDifference, add_zero] using hsum.add hmass
  have hmajor (m : ℕ) :
      limsup (fun n => traceDistance a (T n) S) atTop ≤
        ENNReal.ofReal (4 * Real.sqrt (lostMass a S m) + 2 * lostMass a S m) := by
    have hbound : Tendsto (fun n => ENNReal.ofReal
        (2 * Real.sqrt (lostMass a (T n) m) + lostMass a (T n) m +
        (2 * Real.sqrt (lostMass a S m) + lostMass a S m) + blockDifference a (T n) S m))
        atTop (𝓝 (ENNReal.ofReal
          (4 * Real.sqrt (lostMass a S m) + 2 * lostMass a S m))) := by
      have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp (hm m)
      convert ENNReal.tendsto_ofReal
        ((((hroot.const_mul 2).add (hm m)).add_const
          (2 * Real.sqrt (lostMass a S m) + lostMass a S m)).add (he m)) using 1
      · rfl
      · congr 2
        ring
    exact (limsup_le_limsup (Eventually.of_forall
      (fun n => traceDistance_cutoff_bound a (hT n) hS m))).trans_eq hbound.limsup_eq
  have hzero : Tendsto (fun m => ENNReal.ofReal
      (4 * Real.sqrt (lostMass a S m) + 2 * lostMass a S m)) atTop (𝓝 0) := by
    have hmass := lostMass_tendsto a hS
    have hroot : Tendsto (fun m => Real.sqrt (lostMass a S m)) atTop (𝓝 0) := by
      convert Real.continuous_sqrt.continuousAt.tendsto.comp hmass using 1
      · rfl
      · norm_num
    simpa using ENNReal.tendsto_ofReal ((hroot.const_mul 4).add (hmass.const_mul 2))
  exact tendsto_of_le_liminf_of_limsup_le bot_le
    (ge_of_tendsto hzero (Eventually.of_forall hmajor))

theorem KernelTraceConvergenceStatement_holds :
    SFLean.Full.Contrib.ACAL45.KernelTraceConvergenceStatement := by
  intro g j a σ σs hσ hs hc
  exact traceDistance_tendsto_of_coefficients a
    (fun n => THX002.stateOperator_density (hs n) a)
    (THX002.stateOperator_density hσ a)
    (fun i k => stateOperator_pair_tendsto hσ hs hc (a i) (a k))

end SFLean.Full.W.RESID216
