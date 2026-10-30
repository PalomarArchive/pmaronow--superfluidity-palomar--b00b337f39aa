module

public import SFLean.W.RTW066.RootSums
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW066
open SFLean.Full.Routes

theorem noise_probability : IsProbabilityMeasure noiseLaw := by
  change IsProbabilityMeasure OAI.HardSphere.DyadicSkeleton.law
  infer_instance

theorem uniformFinite_probability {A : Type*} [MeasurableSpace A] [Fintype A]
    [Nonempty A] : IsProbabilityMeasure (uniformFinite : Measure A) := by
  constructor
  simp [uniformFinite, ENNReal.inv_mul_cancel, Fintype.card_ne_zero]

theorem winding_probability (K : ℕ) [NeZero K] : IsProbabilityMeasure (windingLaw K) := by
  letI := noise_probability
  letI := uniformFinite_probability (A := Fin K × Fin K)
  unfold windingLaw
  infer_instance

theorem measurable_windingBase (K s : ℕ) :
    Measurable (fun ω : WindingSeed K => windingBase K ω s) := by
  have hf (j : Fin 2) : Measurable (fun ω : WindingSeed K =>
      ⌊position ω.2 j (min s (K-s))⌋) := by
    exact Int.measurable_floor.comp
      ((OAI.HardSphere.DyadicSkeleton.measurable_position j _).comp measurable_snd)
  exact (measurable_of_countable (fun z : (Fin K × Fin K) × (ℤ × ℤ) =>
    ofInt ![(s:ℤ),(z.1.1.val:ℤ)+z.2.1,(z.1.2.val:ℤ)+z.2.2])).comp
      (measurable_fst.prodMk ((hf 0).prodMk (hf 1)))

theorem measurable_winding (K : ℕ) :
    @Measurable (WindingSeed K) (List (Cell K)) inferInstance ⊤ (winding K) := by
  letI : MeasurableSpace (List Vertex) := ⊤
  letI : MeasurableSpace (List (Cell K)) := ⊤
  have hs (s : ℕ) : Measurable (fun ω : WindingSeed K =>
      (refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast) :=
    (measurable_of_countable (fun p : Vertex × Vertex => (refine p.1 p.2).dropLast)).comp
      ((measurable_windingBase K s).prodMk (measurable_windingBase K (s+1)))
  have hm (ts : List ℕ) : Measurable (fun ω : WindingSeed K => ts.flatMap
      (fun s => (refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast)) := by
    induction ts with
    | nil => exact measurable_const
    | cons s ts ih =>
      exact (measurable_of_countable (fun p : List Vertex × List Vertex => p.1 ++ p.2)).comp
        ((hs s).prodMk ih)
  have he (ω : WindingSeed K) : winding K ω =
      (((List.range K).flatMap (fun s =>
        (refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast))).map (project K) := by
    simp [winding, windingLift, SFLean.Full.Routes.segment]
  change Measurable (fun ω => winding K ω)
  simp_rw [he]
  exact (measurable_of_countable (fun P : List Vertex => P.map (project K))).comp
    (hm (List.range K))

theorem integrable_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Measurable f) (L : ℝ)
    (hL : ∀ ω, |f ω| ≤ L) : Integrable f μ := by
  apply (integrable_const L).mono' hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs] using hL ω)

theorem integral_uniform_root {K : ℕ} [NeZero K] (f : Fin K × Fin K → ℝ) :
    (∫ v, f v ∂uniformFinite) = (∑ v, f v) / (K:ℝ)^2 := by
  simp [uniformFinite, integral_smul_measure, ENNReal.toReal_inv, integral_count,
    Fintype.card_prod, pow_two, div_eq_mul_inv, mul_comm]

theorem integral_root_bound {K : ℕ} [NeZero K]
    (f : WindingSeed K × WindingSeed K → ℝ) (hf : Measurable f) (L M : ℝ)
    (hL : ∀ z, |f z| ≤ L)
    (hM : ∀ ω q, (∑ v : Fin K × Fin K, f ((v,ω),q)) ≤ M) :
    Integrable f ((windingLaw K).prod (windingLaw K)) ∧
    (∫ z, f z ∂(windingLaw K).prod (windingLaw K)) ≤ M / (K:ℝ)^2 := by
  letI := noise_probability
  letI := uniformFinite_probability (A := Fin K × Fin K)
  letI := winding_probability K
  have hi := integrable_bounded ((windingLaw K).prod (windingLaw K)) f hf L hL
  refine ⟨hi,?_⟩
  rw [integral_prod_symm _ hi]
  have hq (q : WindingSeed K) :
      Integrable (fun p : WindingSeed K => f (p,q)) (windingLaw K) :=
    integrable_bounded _ _ (hf.comp (measurable_id.prodMk measurable_const)) L
      (fun p => hL (p,q))
  suffices hb : ∀ q : WindingSeed K,
      (∫ p, f (p,q) ∂windingLaw K) ≤ M / (K:ℝ)^2 by
    simpa using integral_mono hi.integral_prod_right
      (integrable_const (M / (K:ℝ)^2)) hb
  intro q
  change (∫ p, f (p,q) ∂uniformFinite.prod noiseLaw) ≤ _
  rw [integral_prod_symm _ (hq q)]
  have hinner (ω : Noise) : (∫ v : Fin K × Fin K, f ((v,ω),q) ∂uniformFinite) ≤
      M / (K:ℝ)^2 := by
    rw [integral_uniform_root]
    exact div_le_div_of_nonneg_right (hM ω q) (sq_nonneg _)
  simpa using integral_mono (hq q).integral_prod_right
    (integrable_const (M / (K:ℝ)^2)) hinner

end SFLean.Full.W.RTW066
