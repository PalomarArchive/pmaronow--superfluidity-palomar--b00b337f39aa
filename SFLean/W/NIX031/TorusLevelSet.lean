module

public import SFLean.Full.Normal.WeakFoundationNodes
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.NIX031
open SFLean.Full.Operators SFLean.Full.Normal

theorem circleLaw_eq (L : Length) [Fact (0 < L.val)] :
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  unfold circleLaw
  change (MeasureSpace.volume.restrict (Ico 0 L.val)).map _ = _
  rw [restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_eq (n : ℕ) (L : Length) [Fact (0 < L.val)] :
    torusLaw n L = (MeasureSpace.volume : Measure (Configuration n L)) := by
  simp only [torusLaw, circleLaw_eq]
  rfl

theorem coordinateShift_eq_add (n : ℕ) (L : Length) (Z : Configuration n L)
    (p : Direction n) (t : ℝ) :
    coordinateShift n L Z p t = Z + coordinateShift n L 0 p t := by
  ext i c
  by_cases hi : i = p.1 <;> by_cases hc : c = p.2 <;>
    simp [coordinateShift, hi, hc]

theorem coordinateShift_add (n : ℕ) (L : Length) (Z : Configuration n L)
    (p : Direction n) (s t : ℝ) :
    coordinateShift n L (coordinateShift n L Z p s) p t =
      coordinateShift n L Z p (s + t) := by
  ext i c
  by_cases hi : i = p.1 <;> by_cases hc : c = p.2 <;>
    simp [coordinateShift, hi, hc, add_assoc]

theorem sliceDerivative_shift (n : ℕ) (L : Length) (f : Configuration n L → ℂ)
    (p : Direction n) (Z : Configuration n L) (t : ℝ) :
    sliceDerivative n L f p (coordinateShift n L Z p t) =
      deriv (fun s => f (coordinateShift n L Z p s)) t := by
  simp only [sliceDerivative, coordinateShift_add]
  simpa only [add_zero] using
    (deriv_comp_const_add (fun s => f (coordinateShift n L Z p s)) t 0)

theorem coordinateShift_lipschitz (n : ℕ) (L : Length) (Z : Configuration n L)
    (p : Direction n) : LipschitzWith 1 (coordinateShift n L Z p) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro c
  by_cases hi : i = p.1
  · subst i
    by_cases hc : c = p.2
    · subst c
      simp only [coordinateShift, Function.update_self, dist_add_left]
      simp only [dist_eq_norm, ← AddCircle.coe_sub]
      exact QuotientAddGroup.norm_mk_le_norm
    · simp [coordinateShift, hc]
  · simp [coordinateShift, hi]

theorem coordinateShift_measurable (n : ℕ) (L : Length) (p : Direction n) :
    Measurable (fun z : Configuration n L × ℝ => coordinateShift n L z.1 p z.2) := by
  have he : (fun z : Configuration n L × ℝ => coordinateShift n L z.1 p z.2) =
      (fun z => z.1 + coordinateShift n L 0 p z.2) :=
    funext fun z => coordinateShift_eq_add n L z.1 p z.2
  rw [he]
  exact (continuous_fst.add
    ((coordinateShift_lipschitz n L 0 p).continuous.comp continuous_snd)).measurable

theorem coordinateShift_measurePreserving (n : ℕ) (L : Length) (p : Direction n)
    (t : ℝ) :
    MeasurePreserving (fun Z => coordinateShift n L Z p t) (torusLaw n L) (torusLaw n L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  rw [torusLaw_eq]
  have he : (fun Z => coordinateShift n L Z p t) =
      (fun Z => Z + coordinateShift n L 0 p t) :=
    funext fun Z => coordinateShift_eq_add n L Z p t
  rw [he]
  simpa only [add_comm] using
    measurePreserving_add_left (MeasureSpace.volume : Measure (Configuration n L))
      (coordinateShift n L 0 p t)

theorem coordinate_levelSet_ae (hslice : CoordinateSliceStatement)
    (hscalar : ScalarLevelSetStatement) (n : ℕ) (L : Length)
    (f h : Configuration n L → ℂ) (K C : ℝ≥0)
    (hf : LipschitzWith K f) (hh : LipschitzWith C h) (p : Direction n) :
    ∀ᵐ Z ∂torusLaw n L, f Z = h Z →
      sliceDerivative n L f p Z = sliceDerivative n L h p Z := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  let P : Configuration n L → Prop := fun Z =>
    f Z = h Z → sliceDerivative n L f p Z = sliceDerivative n L h p Z
  have hP : MeasurableSet {Z | P Z} :=
    ((hf.continuous.measurable.eq hh.continuous.measurable).imp
      ((hslice n L f K hf p).1.eq (hslice n L h C hh p).1)).setOf
  have hpair : MeasurableSet {z : Configuration n L × ℝ |
      P (coordinateShift n L z.1 p z.2)} :=
    hP.preimage (coordinateShift_measurable n L p)
  have htime : ∀ᵐ Z ∂torusLaw n L, ∀ᵐ t ∂realLebesgue,
      P (coordinateShift n L Z p t) := by
    apply Filter.Eventually.of_forall
    intro Z
    have hf' : LipschitzWith K (fun t => f (coordinateShift n L Z p t)) := by
      simpa only [mul_one, Function.comp_def] using
        hf.comp (coordinateShift_lipschitz n L Z p)
    have hh' : LipschitzWith C (fun t => h (coordinateShift n L Z p t)) := by
      simpa only [mul_one, Function.comp_def] using
        hh.comp (coordinateShift_lipschitz n L Z p)
    filter_upwards [hscalar _ _ K C hf' hh'] with t ht
    dsimp [P]
    rw [sliceDerivative_shift, sliceDerivative_shift]
    exact ht
  have hspace : ∀ᵐ t ∂realLebesgue, ∀ᵐ Z ∂torusLaw n L,
      P (coordinateShift n L Z p t) := by
    rw [torusLaw_eq,
      show realLebesgue = (MeasureSpace.volume : Measure ℝ) from rfl] at htime ⊢
    exact (Measure.ae_ae_comm hpair).mp htime
  change ∀ᵐ t ∂(MeasureSpace.volume : Measure ℝ), ∀ᵐ Z ∂torusLaw n L,
    P (coordinateShift n L Z p t) at hspace
  obtain ⟨t, ht⟩ := hspace.exists
  have hmp := coordinateShift_measurePreserving n L p t
  change ∀ᵐ Z ∂torusLaw n L, P Z
  rw [← hmp.map_eq]
  exact (ae_map_iff hmp.aemeasurable hP).mpr ht

theorem weakGradient_ae_slice (hmem : CoordinateMemLpStatement)
    (hibp : CoordinateIntegrationByPartsStatement) (huniq : WeakGradientUniqueStatement)
    (n : ℕ) (L : Length) (f : Configuration n L → ℂ) (K : ℝ≥0)
    (g : Direction n → TorusL2 n L) (hf : LipschitzWith K f)
    (hg : HasWeakGradient n L f g) :
    ∀ᵐ Z ∂torusLaw n L, ∀ p, g p Z = sliceDerivative n L f p Z := by
  obtain ⟨hmf, hmd⟩ := hmem n L f K hf
  have hweak : HasWeakGradient n L f
      (fun p => (hmd p).toLp (sliceDerivative n L f p)) := by
    refine ⟨hmf, ?_⟩
    intro τ hτ p
    obtain ⟨hi, hj, he⟩ := hibp n L f K hf τ hτ p
    have hae : (fun Z => (hmd p).toLp (sliceDerivative n L f p) Z * τ Z) =ᵐ[torusLaw n L]
        (fun Z => sliceDerivative n L f p Z * τ Z) := by
      filter_upwards [MemLp.coeFn_toLp (hmd p)] with Z hZ
      rw [hZ]
    exact ⟨hi, hj.congr hae.symm,
      he.trans (congrArg Neg.neg (integral_congr_ae hae).symm)⟩
  have he := huniq n L f g _ hg hweak
  rw [he]
  exact ae_all_iff.mpr fun p => MemLp.coeFn_toLp (hmd p)

theorem TorusLevelSetAssemblyStatement_holds :
    SFLean.Full.Normal.TorusLevelSetAssemblyStatement := by
  intro hslice hmem hibp hscalar huniq n L f h K C g k hf hh hg hk
  have hfg := weakGradient_ae_slice hmem hibp huniq n L f K g hf hg
  have hhk := weakGradient_ae_slice hmem hibp huniq n L h C k hh hk
  have hlevel : ∀ᵐ Z ∂torusLaw n L, ∀ p,
      f Z = h Z → sliceDerivative n L f p Z = sliceDerivative n L h p Z :=
    ae_all_iff.mpr fun p => coordinate_levelSet_ae hslice hscalar n L f h K C hf hh p
  filter_upwards [hfg, hhk, hlevel] with Z hfZ hhZ hZ
  intro he p
  exact (hfZ p).trans ((hZ p he).trans (hhZ p).symm)

end SFLean.Full.W.NIX031
