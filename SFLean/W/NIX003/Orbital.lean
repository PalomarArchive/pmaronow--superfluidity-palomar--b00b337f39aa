module

public import SFLean.Full.Normal.FrameNodes
public import SFLean.W.OPW009.Density
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX003
open SFLean.Full.Operators SFLean.Full.Normal

theorem singleLaw_finite (L : Length) : IsFiniteMeasure (singleLaw L) := by
  letI : IsFiniteMeasure (circleLaw L) := by
    rw [SFLean.Full.W.OPW009.circleLaw_eq]
    infer_instance
  unfold singleLaw
  infer_instance

theorem insert_measurePreserving (n : ℕ) (L : Length) :
    MeasurePreserving (fun z : Configuration n L × Torus L => insert z.1 z.2)
      ((torusLaw n L).prod (singleLaw L)) (torusLaw (n + 1) L) := by
  letI := singleLaw_finite L
  have h := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => singleLaw L) 0).symm
  simpa [SFLean.Full.Normal.insert, torusLaw, singleLaw,
    MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Function.comp_def] using
      h.comp Measure.measurePreserving_swap

theorem cutoff_continuous (a : ℝ) : Continuous (cutoff a) := by
  unfold cutoff
  fun_prop

theorem rawOrbital_continuous (n : ℕ) (L : Length) (a : ℝ) :
    Continuous (fun z : Configuration n L × Torus L => rawOrbital n L a z.1 z.2) := by
  classical
  unfold rawOrbital nearestCutoff
  split_ifs with hn
  · fun_prop
  · haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    have hc : Continuous (fun z : Configuration n L × Torus L =>
        sInf (range (fun i : Fin n => cutoff a (torusDistance L z.2 (z.1 i))))) := by
      simpa only [image_univ] using isCompact_univ.continuous_sInf
        (f := fun (z : Configuration n L × Torus L) (i : Fin n) =>
          cutoff a (torusDistance L z.2 (z.1 i))) (by
          apply continuous_prod_of_discrete_right.mpr
          intro i
          change Continuous (fun z : Configuration n L × Torus L =>
            cutoff a (torusDistance L z.2 (z.1 i)))
          unfold torusDistance cutoff
          fun_prop)
    exact continuous_const.mul hc

theorem rawOrbital_memLp (n : ℕ) (L : Length) (a : ℝ) (X : Configuration n L) :
    MemLp (rawOrbital n L a X) 2 (singleLaw L) := by
  letI := singleLaw_finite L
  exact ((rawOrbital_continuous n L a).comp (continuous_const.prodMk continuous_id)
    ).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem orbital_memLp (n : ℕ) (L : Length) (a : ℝ) (X : Configuration n L) :
    MemLp (orbital n L a X) 2 (singleLaw L) := by
  change MemLp (fun y => rawOrbital n L a X y / Real.sqrt (orbitalMass n L a X))
    2 (singleLaw L)
  simpa only [div_eq_mul_inv] using
    (rawOrbital_memLp n L a X).mul_const (Real.sqrt (orbitalMass n L a X))⁻¹

theorem orbital_sq_integral_le (n : ℕ) (L : Length) (a : ℝ) (X : Configuration n L) :
    (∫ y, orbital n L a X y ^ 2 ∂singleLaw L) ≤ 1 := by
  have hm : 0 ≤ orbitalMass n L a X := integral_nonneg (fun _ => sq_nonneg _)
  rcases eq_or_lt_of_le hm with hm0 | hmpos
  · simp [orbital, ← hm0]
  · have he : (fun y => orbital n L a X y ^ 2) =
        fun y => rawOrbital n L a X y ^ 2 / orbitalMass n L a X := by
      funext y
      rw [orbital, div_pow, Real.sq_sqrt hm]
    rw [he, integral_div, ← orbitalMass, div_self hmpos.ne']

theorem orbital_measurable (n : ℕ) (L : Length) (a : ℝ) :
    Measurable (fun z : Configuration n L × Torus L => orbital n L a z.1 z.2) := by
  letI := singleLaw_finite L
  have hmass : Measurable (orbitalMass n L a) :=
    ((rawOrbital_continuous n L a).pow 2).stronglyMeasurable.integral_prod_right'.measurable
  exact (rawOrbital_continuous n L a).measurable.div
    (hmass.sqrt.comp measurable_fst)

theorem character_measurable (L : Length) (p : Fin 3 → ℤ) :
    Measurable (character L p) := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  have hr (c : Fin 3) : Measurable (fun y : Torus L =>
      (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (y c)).val) :=
    measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIco L.val 0).measurable.comp (measurable_pi_apply c))
  unfold character
  exact Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.measurable_ofReal.comp (Finset.measurable_sum _ (fun c _ =>
      measurable_const.mul (hr c)))))

theorem character_norm (L : Length) (p : Fin 3 → ℤ) (y : Torus L) :
    ‖character L p y‖ = 1 := by
  simp [character, Complex.norm_exp]

theorem orbital_permute (n : ℕ) (L : Length) (a : ℝ)
    (σ : Equiv.Perm (Fin n)) (X : Configuration n L) (y : Torus L) :
    orbital n L a (torusPermute σ X) y = orbital n L a X y := by
  have hr : rawOrbital n L a (torusPermute σ X) = rawOrbital n L a X := by
    funext z
    unfold rawOrbital nearestCutoff torusPermute
    congr 2
    exact congrArg sInf
      (σ.surjective.range_comp (fun i => cutoff a (torusDistance L z (X i))))
  simp only [orbital, orbitalMass, hr]

end SFLean.Full.W.NIX003
