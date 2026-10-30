module

public import SFLean.Full.Area.AlgebraProofs

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace SFLean.Full.W.ARW003

open SFLean.Full.Area SFLean.Full.Defs.Paths

theorem singleArea_zero_of_not_converges {a : R3} {x : Path}
    (h : ¬ converges a x) : singleArea a x = 0 := by
  classical
  change ¬ ∃ v, Tendsto (fun m => singleLeftSum m a x) atTop (𝓝 v) at h
  simp only [singleArea, ite_eq_right h]

theorem converges_of_leftInverse {a b : R3} {x y : Path} {f g : R3 → R3}
    (hg : Continuous g) (hgf : Function.LeftInverse g f)
    (hs : ∀ m, singleLeftSum m b y = f (singleLeftSum m a x)) :
    converges b y → converges a x := by
  rintro ⟨v, hv⟩
  refine ⟨g v, ?_⟩
  simpa only [Function.comp_def, hs, hgf _] using (hg.tendsto v).comp hv

theorem singleArea_transform {a b : R3} {x y : Path} {f g : R3 → R3}
    (hf : Continuous f) (hg : Continuous g) (hgf : Function.LeftInverse g f)
    (hf0 : f 0 = 0)
    (hs : ∀ m, singleLeftSum m b y = f (singleLeftSum m a x)) :
    singleArea b y = f (singleArea a x) := by
  classical
  by_cases hx : converges a x
  · apply singleArea_eq_of_tendsto
    simpa only [Function.comp_def, hs] using
      (hf.tendsto (singleArea a x)).comp (singleArea_tendsto hx)
  · have hy : ¬ converges b y := fun hy =>
      hx (converges_of_leftInverse hg hgf hs hy)
    rw [singleArea_zero_of_not_converges hy, singleArea_zero_of_not_converges hx, hf0]

theorem LimitTransformsStatement_holds : SFLean.Full.Area.LimitTransformsStatement := by
  intro hdtrans hsim hrot hrev hdyad
  obtain ⟨hs, hr, hv⟩ := hdtrans hsim hrot hrev hdyad
  refine ⟨?_, ?_, ?_⟩
  · intro a v c x
    by_cases hc : c = 0
    · subst c
      have hz : ∀ m, singleLeftSum m (0 • a + v) (affinePath 0 v x) = 0 := by
        intro m
        simpa only [zero_pow (by decide : 2 ≠ 0), zero_smul] using hs m a v 0 x
      have ht : Tendsto (fun m => singleLeftSum m (0 • a + v) (affinePath 0 v x))
          atTop (𝓝 (0 : R3)) := by
        simpa only [hz] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : R3)) atTop (𝓝 0))
      simpa only [zero_pow (by decide : 2 ≠ 0), zero_smul] using
        singleArea_eq_of_tendsto ht
    · exact singleArea_transform
        (f := fun w => c^2 • w) (g := fun w => (c^2)⁻¹ • w)
        (continuous_const_smul (c^2)) (continuous_const_smul ((c^2)⁻¹))
        (fun w => inv_smul_smul₀ (pow_ne_zero 2 hc) w) (smul_zero _) (fun m => hs m a v c x)
  · intro a Q x
    have hd : determinant Q ≠ 0 := Q.toLinearEquiv.isUnit_det'.ne_zero
    exact singleArea_transform
      (f := fun w => determinant Q • Q w)
      (g := fun w => Q.symm ((determinant Q)⁻¹ • w))
      (Q.continuous.const_smul (determinant Q))
      (Q.symm.continuous.comp (continuous_const_smul ((determinant Q)⁻¹)))
      (fun w => by simp only [inv_smul_smul₀ hd, Q.symm_apply_apply])
      (by simp only [map_zero, smul_zero]) (fun m => hr m a Q x)
  · intro a x
    exact singleArea_transform (f := fun w => -w) (g := fun w => -w)
      continuous_neg continuous_neg (fun w => neg_neg w) neg_zero (fun m => hv m a x)

end SFLean.Full.W.ARW003
