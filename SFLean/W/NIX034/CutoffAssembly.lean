module

public import SFLean.W.NIX034.WeakCalculus

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX034

open SFLean.Full.Operators SFLean.Full.Normal

theorem selected_weak_gradient {n : ℕ} {L : Length} {f : Configuration n L → ℂ}
    (h : ∃ g, HasWeakGradient n L f g) :
    HasWeakGradient n L f (weakGradient n L f) :=
  Classical.epsilon_spec h

theorem raw_zero_weak (L : Length) (a : ℝ) :
    HasWeakGradient 1 L (rawFunction 0 L a) (fun _ => 0) := by
  have he : rawFunction 0 L a = fun _ => (((Real.sqrt (L.val ^ 3))⁻¹ : ℝ) : ℂ) := by
    funext Z
    simp [rawFunction, rawOrbital, nearestCutoff]
  rw [he]
  exact weak_gradient_const 1 L ((Real.sqrt (L.val ^ 3))⁻¹ : ℝ)

theorem raw_zero_lipschitz (L : Length) (a : ℝ) :
    LipschitzWith 0 (rawFunction 0 L a) := by
  simp [rawFunction, rawOrbital, nearestCutoff]

theorem CutoffAssemblyStatement_holds : SFLean.Full.Normal.CutoffAssemblyStatement := by
  classical
  intro _ _ hfinite hunique hshell
  have hproperties : ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a →
      (HasWeakGradient (n + 1) L (rawFunction n L a) (rawGradient n L a) ∧
        ∃ K : ℝ≥0, LipschitzWith K (rawFunction n L a)) ∧
      ∀ᵐ Z ∂torusLaw (n + 1) L,
        (∑ p, ‖rawGradient n L a p Z‖ ^ 2) ≤
          2 / (L.val ^ 3 * a ^ 2) *
            ∑ i : Fin n, if 2 * a < torusDistance L (Z 0) (Z i.succ) ∧
              torusDistance L (Z 0) (Z i.succ) < 3 * a then 1 else 0 := by
    intro n L a ha
    cases n with
    | zero =>
      have hselected := selected_weak_gradient ⟨_, raw_zero_weak L a⟩
      have heq : rawGradient 0 L a = fun _ => 0 :=
        hunique _ _ _ _ _ hselected (raw_zero_weak L a)
      refine ⟨⟨hselected, 0, raw_zero_lipschitz L a⟩, ?_⟩
      filter_upwards [Lp.coeFn_zero ℂ 2 (torusLaw 1 L)] with Z hZ
      change (0 : TorusL2 1 L) Z = 0 at hZ
      have hgrad (p : Direction 1) : rawGradient 0 L a p Z = 0 := by
        rw [heq]
        exact hZ
      have hsum : (∑ p, ‖rawGradient 0 L a p Z‖ ^ 2) = 0 := by
        apply Finset.sum_eq_zero
        intro p _
        rw [hgrad p, norm_zero, zero_pow (by decide)]
      rw [hsum]
      simp
    | succ m =>
      choose K g hl hg hb using hshell (m + 1) L a ha
      let f : Fin (m + 1) → Configuration (m + 1 + 1) L → ℝ :=
        fun i Z => cutoff a (torusDistance L (Z 0) (Z i.succ))
      have hlreal : ∀ i, LipschitzWith (K i) (f i) := by
        intro i
        exact (Complex.isometry_ofReal.lipschitzWith_iff (K i)).mp (hl i)
      obtain ⟨h, hmin, hactive⟩ :=
        hfinite (m + 1 + 1) m L f K hlreal g hg
      let c : ℝ := (Real.sqrt (L.val ^ 3))⁻¹
      have hrfun : rawFunction (m + 1) L a =
          fun Z => (c : ℂ) * ((sInf (Set.range (fun i => f i Z)) : ℝ) : ℂ) := by
        funext Z
        simp [rawFunction, rawOrbital, nearestCutoff, tailConfiguration, c, f]
      have hrgrad := weak_gradient_const_mul hmin (c : ℂ)
      rw [← hrfun] at hrgrad
      have hselected := selected_weak_gradient ⟨_, hrgrad⟩
      have heq : rawGradient (m + 1) L a = fun p => (c : ℂ) • h p :=
        hunique _ _ _ _ _ hselected hrgrad
      have hlcomplex : LipschitzWith (∑ i, K i)
          (fun Z => ((sInf (Set.range (fun i => f i Z)) : ℝ) : ℂ)) :=
        (Complex.isometry_ofReal.lipschitzWith_iff _).mpr
          (finite_minimum_lipschitz f K hlreal)
      have hlscaled : LipschitzWith (‖(c : ℂ)‖₊ * ∑ i, K i) (rawFunction (m + 1) L a) := by
        rw [hrfun]
        simpa only [Function.comp_def, smul_eq_mul] using
          (lipschitzWith_smul (β := ℂ) (c : ℂ)).comp hlcomplex
      refine ⟨⟨hselected, _, hlscaled⟩, ?_⟩
      filter_upwards [hactive, Filter.eventually_all.mpr hb,
        Filter.eventually_all.mpr (fun p => Lp.coeFn_smul (c : ℂ) (h p))] with Z hZ hbs hscale
      obtain ⟨i, _, hi⟩ := hZ
      have hc : c ^ 2 = (L.val ^ 3)⁻¹ := by
        dsimp [c]
        rw [inv_pow, Real.sq_sqrt (pow_nonneg L.property.le _)]
      have hrepr (p : Direction (m + 1 + 1)) :
          rawGradient (m + 1) L a p Z = (c : ℂ) * g i p Z := by
        have hscale' : ((c : ℂ) • h p) Z = (c : ℂ) * h p Z := hscale p
        rw [heq, hscale', hi p]
      have hsum : (∑ p, ‖rawGradient (m + 1) L a p Z‖ ^ 2) =
          c ^ 2 * ∑ p, ‖g i p Z‖ ^ 2 := by
        simp_rw [hrepr, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        rw [← Finset.mul_sum, sq_abs]
      have hsingle : (if 2 * a < torusDistance L (Z 0) (Z i.succ) ∧
            torusDistance L (Z 0) (Z i.succ) < 3 * a then 2 / a ^ 2 else 0) ≤
          (2 / a ^ 2) * ∑ j : Fin (m + 1),
            if 2 * a < torusDistance L (Z 0) (Z j.succ) ∧
              torusDistance L (Z 0) (Z j.succ) < 3 * a then 1 else 0 := by
        rw [Finset.mul_sum]
        simp only [mul_ite, mul_one, mul_zero]
        exact Finset.single_le_sum
          (f := fun j : Fin (m + 1) =>
            if 2 * a < torusDistance L (Z 0) (Z j.succ) ∧
              torusDistance L (Z 0) (Z j.succ) < 3 * a then 2 / a ^ 2 else (0 : ℝ))
          (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)
      calc
        (∑ p, ‖rawGradient (m + 1) L a p Z‖ ^ 2) =
            c ^ 2 * ∑ p, ‖g i p Z‖ ^ 2 := hsum
        _ ≤ c ^ 2 * ((2 / a ^ 2) * ∑ j : Fin (m + 1),
            if 2 * a < torusDistance L (Z 0) (Z j.succ) ∧
              torusDistance L (Z 0) (Z j.succ) < 3 * a then 1 else 0) :=
          mul_le_mul_of_nonneg_left ((hbs i).trans hsingle) (sq_nonneg c)
        _ = 2 / (L.val ^ 3 * a ^ 2) * ∑ j : Fin (m + 1),
            if 2 * a < torusDistance L (Z 0) (Z j.succ) ∧
              torusDistance L (Z 0) (Z j.succ) < 3 * a then 1 else 0 := by
          rw [hc]
          simp only [div_eq_mul_inv, mul_inv]
          ring
  exact ⟨fun n L a ha => (hproperties n L a ha).1,
    fun n L a ha => (hproperties n L a ha).2⟩

end SFLean.Full.W.NIX034
