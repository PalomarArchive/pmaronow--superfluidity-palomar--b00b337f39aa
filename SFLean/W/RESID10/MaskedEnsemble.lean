module

public import SFLean.Full.Contrib.RESID10.MaskedSlices
public import SFLean.W.ACAL37.Ensemble

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID10

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THX006

theorem count_family_memLp {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [SFinite μ]
    {v : ℕ → Ω → E} (hm : ∀ n, StronglyMeasurable (v n))
    (hv : ∀ n, MemLp (v n) 2 μ)
    (hs : Summable (fun n => ∫ x, ‖v n x‖ ^ 2 ∂μ)) :
    MemLp (fun z : ℕ × Ω => v z.1 z.2) 2 (Measure.count.prod μ) := by
  apply (memLp_two_iff_integrable_sq_norm
    (stronglyMeasurable_countable_family hm).aestronglyMeasurable).mpr
  apply integrable_count_prod
    (fun n => (hm n).norm.pow 2)
    (fun n => (memLp_two_iff_integrable_sq_norm (hm n).aestronglyMeasurable).mp (hv n))
  simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using hs

theorem count_family_mem_formDomain {g : Geometry} {i : ℕ} {r : ℝ} {O : Set Point}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {v : ℕ → Ω → Jet g i} (hm : ∀ n, StronglyMeasurable (v n))
    (hf : ∀ n, ∀ᵐ z ∂μ, v n z ∈ formDomain g r i O true) :
    ∀ᵐ z ∂Measure.count.prod μ, v z.1 z.2 ∈ formDomain g r i O true := by
  borelize (Jet g i)
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr (Measure.ae_count_iff.mpr hf)
  exact (formDomain_closed g r i O true).measurableSet.preimage
    (stronglyMeasurable_countable_family hm).measurable

def insideRepresentative {g : Geometry} {J : ℕ} (σ : State g J) (m : Masks)
    (j : Fin (J+1)) (w : ℝ) (z : ℕ × Config (J-j.val)) (X : Config j.val) : ℂ :=
  (Real.sqrt ((Nat.choose J j.val : ℝ) / w) : ℂ) *
    (sectorFactor m j.val (joinConfig (Nat.le_of_lt_succ j.isLt) X z.2) : ℂ) *
      (Real.sqrt (σ.weight z.1) : ℂ) *
        (σ.vector z.1).1 (joinConfig (Nat.le_of_lt_succ j.isLt) X z.2)

theorem weightedJet_scalar_join {g : Geometry} {J : ℕ} (σ : State g J)
    (j : Fin (J+1)) (n : ℕ) :
    ∀ᵐ Z ∂configLaw g (J-j.val), ∀ᵐ X ∂configLaw g j.val,
      (SFLean.Full.W.ACAL37.weightedJet σ n).1
        (joinConfig (Nat.le_of_lt_succ j.isLt) X Z) =
          (Real.sqrt (σ.weight n) : ℂ) *
            (σ.vector n).1 (joinConfig (Nat.le_of_lt_succ j.isLt) X Z) := by
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g j.val
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g (J-j.val)
  have h := (SFLean.Full.W.THW008.joinConfig_measurePreserving g
    (Nat.le_of_lt_succ j.isLt)).quasiMeasurePreserving.ae
      (Lp.coeFn_smul (Real.sqrt (σ.weight n) : ℂ) (σ.vector n).1)
  have h' := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := configLaw g (J-j.val))
      (ν := configLaw g j.val)).quasiMeasurePreserving.ae h)
  simpa only [SFLean.Full.W.ACAL37.weightedJet, Prod.smul_fst,
    Pi.smul_apply, smul_eq_mul, Prod.fst_swap, Prod.snd_swap] using h'

theorem masked_ensemble_of_pure_slices
    (h : SFLean.Full.Contrib.RESID10.InsideMaskSliceStatement)
    (q : SFLean.Full.Contrib.SUPT.Job) (hp : parametersValid (SFLean.Full.Contrib.AFD.energy q))
    {J : ℕ} {O : Set Point} {m : Masks}
    {σ : State (SFLean.Full.Contrib.AFD.energy q).geometry J}
    (hO : IsOpen O) (hm : masksValid (SFLean.Full.Contrib.AFD.energy q).geometry O m)
    (hσ : stateValid (radius (SFLean.Full.Contrib.AFD.energy q)) univ σ)
    (hk : finiteKinetic σ) (j : Fin (J+1)) (w : ℝ) :
    ∃ v : ℕ × Config (J-j.val) → Jet (SFLean.Full.Contrib.AFD.energy q).geometry j.val,
      StronglyMeasurable v ∧
      MemLp v 2 (Measure.count.prod
        (configLaw (SFLean.Full.Contrib.AFD.energy q).geometry (J-j.val))) ∧
      (∀ᵐ z ∂Measure.count.prod
          (configLaw (SFLean.Full.Contrib.AFD.energy q).geometry (J-j.val)),
        v z ∈ formDomain (SFLean.Full.Contrib.AFD.energy q).geometry
          (radius (SFLean.Full.Contrib.AFD.energy q)) j.val O true) ∧
      (∀ᵐ z ∂Measure.count.prod
          (configLaw (SFLean.Full.Contrib.AFD.energy q).geometry (J-j.val)),
        (v z).1 =ᵐ[configLaw (SFLean.Full.Contrib.AFD.energy q).geometry j.val]
          insideRepresentative σ m j w z) := by
  let g := (SFLean.Full.Contrib.AFD.energy q).geometry
  let r := radius (SFLean.Full.Contrib.AFD.energy q)
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g j.val
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g (J-j.val)
  obtain ⟨C, hC, hslice⟩ := h q hp J O m hO hm j
  have heach (n : ℕ) := hslice (SFLean.Full.W.ACAL37.weightedJet σ n)
    (SFLean.Full.W.ACAL37.weightedJet_mem_formDomain hσ n)
  choose V hVm hVl hVf hVr hVb using heach
  have hs : Summable (fun n => ∫ Z, ‖V n Z‖ ^ 2 ∂configLaw g (J-j.val)) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => sq_nonneg _)
      hVb
    simpa only [SFLean.Full.W.ACAL37.weightedJet_scalar_norm_sq σ hσ.1,
      SFLean.Full.W.THW025.weight_mul_norm_sq (stateValid_spectral hσ),
      SFLean.Full.W.ACAL37.weightedJet_kinetic σ hσ.1] using
      (hσ.2.1.summable.add hk).mul_left C
  let a : ℂ := Real.sqrt ((Nat.choose J j.val : ℝ) / w)
  let v : ℕ × Config (J-j.val) → Jet g j.val := fun z => a • V z.1 z.2
  have hvm : StronglyMeasurable v :=
    (stronglyMeasurable_countable_family hVm).const_smul a
  have hvl : MemLp v 2 (Measure.count.prod (configLaw g (J-j.val))) :=
    (count_family_memLp hVm hVl hs).const_smul a
  have hvf : ∀ᵐ z ∂Measure.count.prod (configLaw g (J-j.val)),
      v z ∈ formDomain g r j.val O true := by
    filter_upwards [count_family_mem_formDomain hVm hVf] with z hz
    exact (SFLean.Full.W.THW019.formSubmodule g r j.val O true).smul_mem a hz
  refine ⟨v, hvm, hvl, hvf, ?_⟩
  have hrep (n : ℕ) : ∀ᵐ Z ∂configLaw g (J-j.val),
      (v (n,Z)).1 =ᵐ[configLaw g j.val] insideRepresentative σ m j w (n,Z) := by
    filter_upwards [hVr n, weightedJet_scalar_join σ j n] with Z hz hw
    filter_upwards [hz, hw, Lp.coeFn_smul a (V n Z).1] with X hx hwX ha
    change (a • (V n Z).1) X = _
    rw [ha]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx, hwX]
    dsimp only [insideRepresentative, a]
    ring
  have hall := ae_all_iff.mpr hrep
  exact (Measure.quasiMeasurePreserving_snd.ae hall).mono (fun z hz => hz z.1)

end SFLean.Full.W.RESID10
