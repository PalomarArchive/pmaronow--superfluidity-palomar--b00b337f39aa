module

public import SFLean.W.MGX047.Measurability
public import Mathlib.Probability.Independence.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX047
open SFLean.Full.Defs SFLean.Full.Magnetic

def particleNoise {N : ℕ} (i : Fin N)
    (w : Paths.Direction N → C(Paths.Time, ℝ)) :
    Paths.Direction 1 → C(Paths.Time, ℝ) := fun d => w (i,d.2)

theorem particleNoise_preserving {N : ℕ} (i : Fin N) :
    MeasurePreserving (particleNoise i) (coordinateWiener N) (coordinateWiener 1) := by
  letI : IsProbabilityMeasure Paths.wiener := by
    unfold Paths.wiener Paths.noiseLaw
    infer_instance
  have hi := ProbabilityTheory.iIndepFun_pi
    (μ := fun _ : Paths.Direction N => Paths.wiener)
    (X := fun _ => id) (fun _ => aemeasurable_id)
  have hinj : Function.Injective (fun d : Paths.Direction 1 => (i,d.2)) := by
    intro d e h
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · exact congrArg (fun z : Fin N × Fin 3 => z.2) h
  have hind := hi.precomp hinj
  have hm := hind.map_fun_eq_pi_map
    (fun d => (measurable_pi_apply (i,d.2)).aemeasurable)
  refine ⟨Measurable.of_eval fun d => measurable_pi_apply (i,d.2), ?_⟩
  change (Measure.pi (fun _ : Paths.Direction N => Paths.wiener)).map
    (fun w (d : Paths.Direction 1) => w (i,d.2)) = _
  simpa only [particleNoise, coordinateWiener, Function.id_def, Measure.pi_map_eval,
    measure_univ, Finset.prod_const_one, one_smul] using hm

theorem particle_area_eq {N : ℕ} (i : Fin N) (t : ℝ) (X : Paths.Start N)
    (a : Paths.R3) (w : Paths.Direction N → C(Paths.Time, ℝ)) :
    Paths.singleArea a (Paths.containerParticlePath N (euclideanTrajectory N t X w) i) =
      euclideanArea a (euclideanTrajectory 1 t (fun _ => X i) (particleNoise i w)) := by
  simp only [euclideanArea, Fin.sum_univ_one]
  rfl

theorem memLp_euclideanArea (h7 : N7FreeMomentStatement) (N : ℕ) (t : ℝ)
    (X : Paths.Start N) (a : Paths.R3) (ht : 0 < t) :
    MemLp (fun w => euclideanArea a (euclideanTrajectory N t X w)) 2
      (coordinateWiener N) := by
  unfold euclideanArea
  apply memLp_finsetSum
  intro i _
  have h := (h7 t (X i) a ht).1.comp_measurePreserving (particleNoise_preserving i)
  simpa only [Function.comp_def, ← particle_area_eq] using h

theorem memLp_freePhase (h7 : N7FreeMomentStatement) (p : Problem) (t : ℝ)
    (X : State p) (ht : 0 < t) :
    MemLp (freePhase p t X) 2 (coordinateWiener p.N) := by
  exact (memLp_euclideanArea h7 p.N t (Paths.representative p.N p.M X) p.center ht).const_inner
    p.field

theorem integrable_freePhase_sq (h7 : N7FreeMomentStatement) (p : Problem) (t : ℝ)
    (X : State p) (ht : 0 < t) :
    Integrable (fun w => (freePhase p t X w)^2) (coordinateWiener p.N) := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    (memLp_freePhase h7 p t X ht).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)

theorem particle_area_moment (h7 : N7FreeMomentStatement) {N : ℕ}
    (i : Fin N) (t : ℝ) (X : Paths.Start N) (a : Paths.R3) (ht : 0 < t) :
    (∫ w, ‖Paths.singleArea a
      (Paths.containerParticlePath N (euclideanTrajectory N t X w) i)‖^2
        ∂coordinateWiener N) = 3*t^2 + t*‖X i-a‖^2 := by
  have hp := particleNoise_preserving i
  have hm := (h7 t (X i) a ht).2.2.2.1.aestronglyMeasurable
  rw [← hp.map_eq] at hm
  simp_rw [particle_area_eq]
  rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]
  exact (h7 t (X i) a ht).2.2.2.2

theorem norm_sum_sq_le {E : Type*} [SeminormedAddCommGroup E] {ι : Type*}
    [Fintype ι] (v : ι → E) :
    ‖∑ i, v i‖^2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖v i‖^2 := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ))
    (fun i => ‖v i‖)
  calc
    ‖∑ i, v i‖^2 ≤ (∑ i, ‖v i‖)^2 := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ _ := by simpa using hs

theorem integral_freePhase_sq_le (h7 : N7FreeMomentStatement) (p : Problem) (t : ℝ)
    (X : State p) (ht : 0 < t) :
    (∫ w, (freePhase p t X w)^2 ∂coordinateWiener p.N) ≤
      ‖p.field‖^2 * (p.N : ℝ) *
        ∑ i, (3*t^2 + t*‖Paths.representative p.N p.M X i-p.center‖^2) := by
  let A := fun (i : Fin p.N) (w : Paths.Direction p.N → C(Paths.Time, ℝ)) =>
    Paths.singleArea p.center
      (Paths.containerParticlePath p.N (liftedFreePath p t X w) i)
  have hA (i : Fin p.N) : Integrable (fun w => ‖A i w‖^2) (coordinateWiener p.N) := by
    have h := ((h7 t (Paths.representative p.N p.M X i) p.center ht).1.comp_measurePreserving
      (particleNoise_preserving i)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    simpa only [Function.comp_def, ← particle_area_eq, A, liftedFreePath] using h
  have hB := (integrable_finsetSum Finset.univ (fun i _ => hA i)).const_mul
    (‖p.field‖^2 * (p.N : ℝ))
  calc
    _ ≤ ∫ w, (‖p.field‖^2 * (p.N : ℝ)) * ∑ i, ‖A i w‖^2 ∂coordinateWiener p.N := by
      apply integral_mono (integrable_freePhase_sq h7 p t X ht) hB
      intro w
      have hi := norm_inner_le_norm (𝕜 := ℝ) p.field
        (euclideanArea p.center (liftedFreePath p t X w))
      calc
        (freePhase p t X w)^2 = ‖freePhase p t X w‖^2 := by rw [Real.norm_eq_abs, sq_abs]
        _ ≤ (‖p.field‖ * ‖∑ i, A i w‖)^2 := by
          gcongr
          exact hi
        _ = ‖p.field‖^2 * ‖∑ i, A i w‖^2 := mul_pow _ _ _
        _ ≤ ‖p.field‖^2 * ((p.N : ℝ) * ∑ i, ‖A i w‖^2) := by
          gcongr
          simpa using norm_sum_sq_le (fun i => A i w)
        _ = _ := by ring
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hA i)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact particle_area_moment h7 i t (Paths.representative p.N p.M X) p.center ht

theorem representative_norm_le (p : Problem) (X : State p) (i : Fin p.N) :
    ‖Paths.representative p.N p.M X i‖ ≤ 3 * p.M.val := by
  rw [EuclideanSpace.norm_eq]
  apply (Real.sqrt_le_left (mul_nonneg (by norm_num) p.M.property.le)).2
  have hc (c : Fin 3) :
      ‖Paths.representative p.N p.M X i c‖^2 ≤ p.M.val^2 := by
    have h := (QuotientAddGroup.equivIcoMod p.M.property 0 (X i c)).property
    change 0 ≤ Paths.representative p.N p.M X i c ∧
      Paths.representative p.N p.M X i c < 0+p.M.val at h
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [h.1, h.2]
  calc
    _ ≤ ∑ _c : Fin 3, p.M.val^2 := Finset.sum_le_sum (fun c _ => hc c)
    _ ≤ (3 * p.M.val)^2 := by simp; nlinarith [sq_nonneg p.M.val]

def phaseMomentBound (p : Problem) (t : ℝ) : ℝ :=
  ‖p.field‖^2 * (p.N : ℝ)^2 *
    (3*t^2 + t*(3*p.M.val + ‖p.center‖)^2)

theorem integral_freePhase_sq_le_uniform (h7 : N7FreeMomentStatement)
    (p : Problem) (t : ℝ) (ht : 0 < t) (X : State p) :
    (∫ w, (freePhase p t X w)^2 ∂coordinateWiener p.N) ≤ phaseMomentBound p t := by
  apply (integral_freePhase_sq_le h7 p t X ht).trans
  have hrep (i : Fin p.N) : ‖Paths.representative p.N p.M X i-p.center‖ ≤
      3*p.M.val + ‖p.center‖ :=
    (norm_sub_le _ _).trans (add_le_add (representative_norm_le p X i) le_rfl)
  calc
    _ ≤ ‖p.field‖^2 * (p.N : ℝ) *
        ∑ _i : Fin p.N, (3*t^2 + t*(3*p.M.val + ‖p.center‖)^2) := by
      gcongr with i
      exact hrep i
    _ = _ := by simp [phaseMomentBound]; ring

end SFLean.Full.W.MGX047
