module

public import SFLean.W.UFK29.PeriodicCoreClosability
public import Mathlib.MeasureTheory.Function.L2Space
public import SFLean.Full.Contrib.HFKA06.Residuals

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped Topology BigOperators ContDiff ComplexConjugate ENNReal MeasureTheory
open Algebra Submodule

namespace SFLean.Full.W.UFK29

open Operators Contrib.BHYP

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)

theorem periodicDerivative_mul {f g : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z)))
    (hg : ContDiff ℝ ∞ (fun z => g (periodicProject ι L z))) :
    periodicDerivative ι L (f * g) = fun i x =>
      periodicDerivative ι L f i x * g x + f x * periodicDerivative ι L g i x := by
  funext i x
  have hfg : ContDiff ℝ ∞ (fun z => (f * g) (periodicProject ι L z)) := by
    simpa [Pi.mul_apply] using hf.mul hg
  have hprod := line_hasDerivAt ι L hfg x i 0
  have hleft := line_hasDerivAt ι L hf x i 0
  have hright := line_hasDerivAt ι L hg x i 0
  have hmul := hleft.mul hright
  have h := hprod.unique hmul
  simpa [line, Pi.single_apply, mul_comm, mul_left_comm, mul_assoc] using h

theorem characterLp_inner_toLp (k : ι → ℤ) {g : Periodic ι L → ℂ}
    (hg : MemLp g 2 (periodicLaw ι L)) :
    inner ℂ (characterLp ι L k) (hg.toLp g) =
      ∫ x, g x * star (character ι L k x) ∂periodicLaw ι L := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (0 < L.val) := ⟨L.property⟩
  letI : CompactSpace (Periodic ι L) := Pi.compactSpace
  letI : IsFiniteMeasure (periodicLaw ι L) := by
    rw [periodicLaw_eq_volume ι L]
    infer_instance
  letI : Measure.WeaklyRegular (periodicLaw ι L) := by
    rw [periodicLaw_eq_volume ι L]
    infer_instance
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hc := (characterMap ι L k).coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicLaw ι L)
  have hc' : (characterLp ι L k : Periodic ι L →ₘ[periodicLaw ι L] ℂ) =ᵐ[periodicLaw ι L]
      character ι L k := by
    change ContinuousMap.toLp 2 (periodicLaw ι L) ℂ (characterMap ι L k) =ᵐ[periodicLaw ι L]
      character ι L k
    exact hc
  filter_upwards [hc', hg.coeFn_toLp] with x hx hy
  rw [hx, hy]
  simp

theorem periodicDerivative_character_neg (k : ι → ℤ) (i : ι) :
    periodicDerivative ι L (character ι L (-k)) i =
      fun x => -frequencyFactor L (k i) * character ι L (-k) x := by
  funext x
  rw [periodicDerivative_character]
  have hfreq : frequencyFactor L (-k i) = -frequencyFactor L (k i) := by
    simp [frequencyFactor]
    ring
  change frequencyFactor L (-k i) * character ι L (-k) x = _
  rw [hfreq]

theorem smooth_character_weak_identity (k : ι → ℤ) (i : ι)
    {f : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z)))
    (hm : MemLp f 2 (periodicLaw ι L))
    (hd : ∀ j, MemLp (periodicDerivative ι L f j) 2 (periodicLaw ι L)) :
    inner ℂ (characterLp ι L k) ((hd i).toLp (periodicDerivative ι L f i)) =
      frequencyFactor L (k i) *
        inner ℂ (characterLp ι L k) (hm.toLp f) := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (0 < L.val) := ⟨L.property⟩
  letI : IsFiniteMeasure (periodicLaw ι L) := by
    rw [periodicLaw_eq_volume ι L]
    infer_instance
  have hcharmeas : AEStronglyMeasurable (character ι L (-k)) (periodicLaw ι L) :=
    (characterMap ι L (-k)).measurable.aestronglyMeasurable
  have hcharbound : ∀ᵐ x ∂periodicLaw ι L, ‖character ι L (-k) x‖ ≤ 1 := by
    filter_upwards [] with x
    simp [character, fourier_norm]
  have hcharTop : MemLp (character ι L (-k)) ⊤ (periodicLaw ι L) :=
    memLp_top_of_bound hcharmeas 1 hcharbound
  have hchar : MemLp (character ι L (-k)) 2 (periodicLaw ι L) :=
    hcharTop.mono_exponent (by norm_num)
  have hfint : Integrable f (periodicLaw ι L) := hm.integrable (by norm_num)
  have hdfint : Integrable (periodicDerivative ι L f i) (periodicLaw ι L) :=
    (hd i).integrable (by norm_num)
  have hterm₁ : Integrable
      (fun x => periodicDerivative ι L (character ι L (-k)) i x * f x)
      (periodicLaw ι L) := by
    have hmul := hchar.integrable_mul hm
    have hconst := hmul.const_mul (-frequencyFactor L (k i))
    rw [show (fun x => periodicDerivative ι L (character ι L (-k)) i x * f x) =
      fun x => (-frequencyFactor L (k i)) * (character ι L (-k) x * f x) by
        funext x
        rw [periodicDerivative_character_neg]
        ring] 
    exact hconst
  have hterm₂ : Integrable
      (fun x => character ι L (-k) x * periodicDerivative ι L f i x)
      (periodicLaw ι L) := hchar.integrable_mul (hd i)
  have hprodSmooth : ContDiff ℝ ∞ (fun z =>
      (character ι L (-k) * f) (periodicProject ι L z)) := by
    exact (character_lift_contDiff ι L (-k)).mul hf
  have hzero := periodicDerivative_integral_zero ι L hprodSmooth i
  rw [periodicDerivative_mul ι L (character_lift_contDiff ι L (-k)) hf] at hzero
  rw [integral_add hterm₁ hterm₂] at hzero
  have hfirst :
      (∫ x, periodicDerivative ι L (character ι L (-k)) i x * f x
        ∂periodicLaw ι L) =
        -frequencyFactor L (k i) *
          (∫ x, character ι L (-k) x * f x ∂periodicLaw ι L) := by
    calc
      _ = ∫ x, -frequencyFactor L (k i) *
          (character ι L (-k) x * f x) ∂periodicLaw ι L := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [periodicDerivative_character_neg]
        ring
      _ = _ := integral_const_mul _ _
  have hint :
      (∫ x, character ι L (-k) x * periodicDerivative ι L f i x
        ∂periodicLaw ι L) =
        frequencyFactor L (k i) *
          (∫ x, character ι L (-k) x * f x ∂periodicLaw ι L) := by
    rw [hfirst] at hzero
    linear_combination hzero
  have hinnerD : inner ℂ (characterLp ι L k)
      ((hd i).toLp (periodicDerivative ι L f i)) =
      ∫ x, character ι L (-k) x * periodicDerivative ι L f i x
        ∂periodicLaw ι L := by
    rw [characterLp_inner_toLp]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [← character_neg]
    ring
  have hinnerF : inner ℂ (characterLp ι L k) (hm.toLp f) =
      ∫ x, character ι L (-k) x * f x ∂periodicLaw ι L := by
    rw [characterLp_inner_toLp]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [← character_neg]
    ring
  rw [hinnerD, hinnerF]
  exact hint

theorem character_weak_identity_on_core (k : ι → ℤ) (i : ι)
    (u : FormJet (PeriodicL2 ι L) ι)
    (hu : u ∈ periodicFormDomain ι L Set.univ) :
    inner ℂ (characterLp ι L k) (gradient u i) =
      frequencyFactor L (k i) * inner ℂ (characterLp ι L k) (scalar u) := by
  let P := FormJet (PeriodicL2 ι L) ι
  let A : P → ℂ := fun v => inner ℂ (characterLp ι L k) (gradient v i)
  let B : P → ℂ := fun v => frequencyFactor L (k i) *
      inner ℂ (characterLp ι L k) (scalar v)
  have hA : Continuous A := by
    change Continuous (fun v : P => inner ℂ (characterLp ι L k)
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => PeriodicL2 ι L) (some i) v))
    exact continuous_const.inner
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => PeriodicL2 ι L) (some i)).continuous
  have hB : Continuous B := by
    change Continuous (fun v : P => frequencyFactor L (k i) * inner ℂ
      (characterLp ι L k)
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => PeriodicL2 ι L) none v))
    exact continuous_const.mul (continuous_const.inner
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => PeriodicL2 ι L) none).continuous)
  have hclosed : IsClosed {v : P | A v = B v} := isClosed_eq hA hB
  have hcore : periodicSmoothJets ι L Set.univ ⊆ {v : P | A v = B v} := by
    rintro v ⟨f, hf, hfc, hfs, hfm, hfd, rfl⟩
    change inner ℂ (characterLp ι L k)
        ((hfd i).toLp (periodicDerivative ι L f i)) =
      frequencyFactor L (k i) * inner ℂ (characterLp ι L k) (hfm.toLp f)
    exact smooth_character_weak_identity ι L k i hf hfm hfd
  have huv : u ∈ {v : P | A v = B v} := closure_minimal hcore hclosed hu
  exact huv

theorem periodicL2_eq_zero_of_character_coefficients (v : PeriodicL2 ι L)
    (hv : ∀ k : ι → ℤ, inner ℂ (characterLp ι L k) v = 0) : v = 0 := by
  let K : Submodule ℂ (PeriodicL2 ι L) := (innerSL ℂ v).ker
  have hKclosed : IsClosed (K : Set (PeriodicL2 ι L)) :=
    ContinuousLinearMap.isClosed_ker (innerSL ℂ v)
  have hspan : Submodule.span ℂ (Set.range (characterLp ι L)) ≤ K := by
    apply Submodule.span_le.2
    rintro _ ⟨k, rfl⟩
    change inner ℂ v (characterLp ι L k) = 0
    exact (inner_eq_zero_symm.mp (hv k))
  have htop : (⊤ : Submodule ℂ (PeriodicL2 ι L)) ≤ K := by
    rw [← characterLp_span_dense ι L]
    exact (Submodule.topologicalClosure_mono hspan).trans_eq
      (hKclosed.submodule_topologicalClosure_eq)
  have hvK : v ∈ K := htop (by simp)
  change inner ℂ v v = 0 at hvK
  exact inner_self_eq_zero.mp hvK

theorem periodicCore_scalar_zero_implies_zero
    (u : FormJet (PeriodicL2 ι L) ι)
    (hu : u ∈ periodicFormDomain ι L Set.univ)
    (hs : scalar u = 0) : u = 0 := by
  have hgrad (i : ι) : gradient u i = 0 := by
    apply periodicL2_eq_zero_of_character_coefficients ι L
    intro k
    have hweak := character_weak_identity_on_core ι L k i u hu
    rw [hs] at hweak
    simpa using hweak
  apply PiLp.ext
  intro p
  cases p with
  | none =>
    change scalar u = 0
    exact hs
  | some i =>
    change gradient u i = 0
    exact hgrad i

theorem PeriodicCoreClosabilityStatement_holds :
    SFLean.Full.Contrib.HFKA06.PeriodicCoreClosabilityStatement := by
  intro ι
  intro _ _ L u hu v hv huv
  have hw : u - v ∈ periodicFormDomain ι L Set.univ := by
    rw [← SFLean.Full.W.HFKA06.periodicCore_eq ι L Set.univ]
    exact (SFLean.Full.W.HFKA06.periodicCore ι L Set.univ).sub_mem hu hv
  have hs : scalar (u - v) = 0 := by
    change scalar u - scalar v = 0
    rw [huv]
    simp
  have hzero := periodicCore_scalar_zero_implies_zero ι L (u - v) hw hs
  exact sub_eq_zero.mp hzero
