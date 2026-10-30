module

public import SFLean.W.MGX052.Chart
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX052
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem coordinateWiener_probability (N : ℕ) : IsProbabilityMeasure (coordinateWiener N) := by
  change IsProbabilityMeasure (OAI.HardSphere.coordinateWiener N)
  infer_instance

def particleWiener (N : ℕ) (i : Fin N)
    (w : Paths.Direction N → C(Paths.Time, ℝ)) : Paths.Direction 1 → C(Paths.Time, ℝ) :=
  fun d => w (i, d.2)

theorem particleWiener_preserving (N : ℕ) (i : Fin N) :
    MeasurePreserving (particleWiener N i) (coordinateWiener N) (coordinateWiener 1) := by
  let : IsProbabilityMeasure Paths.wiener := by
    change IsProbabilityMeasure OAI.HardSphere.Wiener.wiener
    infer_instance
  constructor
  · unfold particleWiener
    fun_prop
  · have hinj : Function.Injective (fun d : Paths.Direction 1 => (i, d.2)) := by
      intro d e h
      have hs : d.2 = e.2 := congrArg (fun z : Fin N × Fin 3 => z.2) h
      exact Prod.ext (Subsingleton.elim _ _) hs
    change (Measure.pi (fun _ : Paths.Direction N => Paths.wiener)).map
      (fun w : Paths.Direction N → C(Paths.Time, ℝ) => fun d : Paths.Direction 1 => w (i, d.2)) =
      Measure.pi (fun _ : Paths.Direction 1 => Paths.wiener)
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : Paths.Direction N => Paths.wiener) hinj)

def rawParticleArea (N : ℕ) (t : ℝ) (X : Paths.Start N) (a : R3) (i : Fin N)
    (w : Paths.Direction N → C(Paths.Time, ℝ)) : R3 :=
  Paths.singleArea a (Paths.containerParticlePath N (euclideanTrajectory N t X w) i)

theorem rawParticleArea_single (N : ℕ) (t : ℝ) (X : Paths.Start N) (a : R3) (i : Fin N)
    (w : Paths.Direction N → C(Paths.Time, ℝ)) :
    rawParticleArea N t X a i w =
      euclideanArea a (euclideanTrajectory 1 t (fun _ => X i) (particleWiener N i w)) := by
  simp only [euclideanArea, Fin.sum_univ_one]
  rfl

theorem rawParticleMoment (h7 : N7FreeMomentStatement) (N : ℕ) {t : ℝ} (ht : 0 < t)
    (X : Paths.Start N) (a : R3) (i : Fin N) :
    Integrable (fun w => ‖rawParticleArea N t X a i w‖ ^ 2) (coordinateWiener N) ∧
    (∫ w, ‖rawParticleArea N t X a i w‖ ^ 2 ∂coordinateWiener N) =
      3 * t ^ 2 + t * ‖X i - a‖ ^ 2 := by
  have hsingle := h7 t (X i) a ht
  let A := fun w => euclideanArea a (euclideanTrajectory 1 t (fun _ => X i) w)
  have hA : MemLp A 2 (coordinateWiener 1) := hsingle.1
  have hi : Integrable (fun w => ‖A w‖ ^ 2) (coordinateWiener 1) := hsingle.2.2.2.1
  have he : (∫ w, ‖A w‖ ^ 2 ∂coordinateWiener 1) = 3 * t ^ 2 + t * ‖X i - a‖ ^ 2 :=
    hsingle.2.2.2.2
  have hp := particleWiener_preserving N i
  have hcomp := (hA.comp_measurePreserving hp).norm.integrable_sq
  have hcompInt : (∫ w, ‖A (particleWiener N i w)‖ ^ 2 ∂coordinateWiener N) =
      ∫ w, ‖A w‖ ^ 2 ∂coordinateWiener 1 := by
    have hmap : AEStronglyMeasurable (fun w => ‖A w‖ ^ 2)
        ((coordinateWiener N).map (particleWiener N i)) := by
      rw [hp.map_eq]
      exact hi.aestronglyMeasurable
    have heq := integral_map hp.measurable.aemeasurable hmap
    rw [hp.map_eq] at heq
    exact heq.symm
  simp_rw [rawParticleArea_single]
  exact ⟨hcomp, hcompInt.trans he⟩

theorem inner_sum_sq_le (N : ℕ) (b : R3) (v : Fin N → R3) :
    (inner ℝ b (∑ i, v i)) ^ 2 ≤
      (N : ℝ) * ‖b‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N => (1 : ℝ))
    (fun i => inner ℝ b (v i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hc
  have hs : (∑ i, (inner ℝ b (v i)) ^ 2) ≤ ‖b‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := (sq_le_sq₀ (abs_nonneg (inner ℝ b (v i)))
      (mul_nonneg (norm_nonneg b) (norm_nonneg (v i)))).2 (abs_real_inner_le_norm b (v i))
    simpa only [sq_abs, mul_pow] using h
  rw [inner_sum]
  calc
    _ ≤ (N : ℝ) * ∑ i, (inner ℝ b (v i)) ^ 2 := hc
    _ ≤ (N : ℝ) * (‖b‖ ^ 2 * ∑ i, ‖v i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)
    _ = _ := by ring

theorem measurable_rawParticleArea (N : ℕ) (t : ℝ) (a : R3) (i : Fin N) :
    Measurable (fun z : (Paths.Direction N → C(Paths.Time, ℝ)) × Paths.Start N =>
      rawParticleArea N t z.2 a i z.1) := by
  have hc : Continuous (fun z : (Paths.Direction N → C(Paths.Time, ℝ)) × Paths.Start N =>
      Paths.containerParticlePath N (euclideanTrajectory N t z.2 z.1) i) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ((Paths.Direction N → C(Paths.Time, ℝ)) × Paths.Start N) ×
      Paths.Time => z.1.2 i + Real.sqrt (2 * t) • WithLp.toLp 2 (fun c => z.1.1 (i, c) z.2))
    fun_prop
  exact (SFLean.Full.W.PATH007.AreaBorelStatement_holds a).1.comp hc.measurable

def phaseConstant (p : Problem) : ℝ :=
  (p.N : ℝ) ^ 2 * ‖p.field‖ ^ 2 * (3 + p.radius ^ 2)

theorem phaseConstant_nonneg (p : Problem) : 0 ≤ phaseConstant p := by
  unfold phaseConstant
  positivity

def areaMajorant (p : Problem) (t : ℝ) (u : Hilbert p)
    (z : (Paths.Direction p.N → C(Paths.Time, ℝ)) × State p) : ℝ := by
  classical
  exact if z.2 ∈ p.domain then
    (p.N : ℝ) * ‖p.field‖ ^ 2 *
      (∑ i, ‖rawParticleArea p.N t (Paths.representative p.N p.M z.2) p.center i z.1‖ ^ 2) *
        ‖u z.2‖ ^ 2 else 0

theorem areaMajorant_nonneg (p : Problem) (t : ℝ) (u : Hilbert p)
    (z : (Paths.Direction p.N → C(Paths.Time, ℝ)) × State p) :
    0 ≤ areaMajorant p t u z := by
  classical
  unfold areaMajorant
  split_ifs <;> positivity

theorem measurable_areaMajorant (p : Problem) (hp : Valid p) (t : ℝ) (u : Hilbert p) :
    Measurable (areaMajorant p t u) := by
  classical
  have hraw (i : Fin p.N) : Measurable (fun z :
      (Paths.Direction p.N → C(Paths.Time, ℝ)) × State p =>
      rawParticleArea p.N t (Paths.representative p.N p.M z.2) p.center i z.1) := by
    have hr : Measurable (Paths.representative p.N p.M) :=
      SFLean.Full.W.PATH025.measurable_representative p.N p.M
    have hmap : Measurable (Prod.map
        (id : (Paths.Direction p.N → C(Paths.Time, ℝ)) → _)
        (Paths.representative p.N p.M)) := measurable_id.prodMap hr
    change Measurable ((fun z : (Paths.Direction p.N → C(Paths.Time, ℝ)) × Paths.Start p.N =>
      rawParticleArea p.N t z.2 p.center i z.1) ∘
      Prod.map (id : (Paths.Direction p.N → C(Paths.Time, ℝ)) → _)
        (Paths.representative p.N p.M))
    exact (measurable_rawParticleArea p.N t p.center i).comp hmap
  unfold areaMajorant
  apply Measurable.ite (hp.2.1.measurableSet.preimage measurable_snd) _ measurable_const
  apply Measurable.mul
  · apply measurable_const.mul
    exact Finset.measurable_fun_sum _ (fun i _ => (hraw i).norm.pow_const 2)
  · exact ((Lp.stronglyMeasurable u).measurable.comp measurable_snd).norm.pow_const 2

theorem areaMajorant_fibre (h7 : N7FreeMomentStatement) (p : Problem) {t : ℝ}
    (ht : 0 < t) (u : Hilbert p) (X : State p) :
    Integrable (fun w => areaMajorant p t u (w, X)) (coordinateWiener p.N) := by
  classical
  by_cases hX : X ∈ p.domain
  · have hs := integrable_finsetSum Finset.univ (fun i _ =>
      (rawParticleMoment h7 p.N ht (Paths.representative p.N p.M X) p.center i).1)
    simpa only [areaMajorant, ite_eq_left hX] using
      (hs.const_mul ((p.N : ℝ) * ‖p.field‖ ^ 2)).mul_const (‖u X‖ ^ 2)
  · simp only [areaMajorant, ite_eq_right hX]
    convert integrable_zero (Paths.Direction p.N → C(Paths.Time, ℝ)) ℝ (coordinateWiener p.N)

theorem areaMajorant_fibre_bound (h7 : N7FreeMomentStatement) (p : Problem) (hp : Valid p)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (u : Hilbert p) (X : State p) :
    (∫ w, areaMajorant p t u (w, X) ∂coordinateWiener p.N) ≤
      phaseConstant p * t * ‖u X‖ ^ 2 := by
  classical
  by_cases hX : X ∈ p.domain
  · simp only [areaMajorant, ite_eq_left hX]
    rw [integral_mul_const, integral_const_mul, integral_finsetSum _
      (fun i _ => (rawParticleMoment h7 p.N ht (Paths.representative p.N p.M X) p.center i).1)]
    simp_rw [(rawParticleMoment h7 p.N ht _ _ _).2]
    have hb (i : Fin p.N) :
        3 * t ^ 2 + t * ‖Paths.representative p.N p.M X i - p.center‖ ^ 2 ≤
          (3 + p.radius ^ 2) * t := by
      have hr := hp.2.2.2.2.2.2.2 X hX i
      have hs := (sq_le_sq₀ (norm_nonneg _) hp.2.2.2.2.2.2.1.le).2 hr
      have ht2 : t ^ 2 ≤ t := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hs ht.le]
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    calc
      _ ≤ ((p.N : ℝ) * ‖p.field‖ ^ 2 * ((p.N : ℝ) * ((3 + p.radius ^ 2) * t))) * ‖u X‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum (by positivity)) (sq_nonneg _)
      _ = _ := by unfold phaseConstant; ring
  · simp only [areaMajorant, ite_eq_right hX, integral_zero]
    exact mul_nonneg (mul_nonneg (phaseConstant_nonneg p) ht.le) (sq_nonneg _)

end SFLean.Full.W.MGX052
