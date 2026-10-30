module

public import SFLean.W.ARW050.GaussianCoefficients

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.ARW050
open SFLean.Full.Defs.Paths SFLean.Full.Area

def term (m : ℕ) (k : Fin (2^m)) (a b : Fin 3) (ξ : Noise3) : ℝ :=
  detailCoordinates m ξ k a * chord m (seriesPath ξ) k b

def termSum (m : ℕ) (a b : Fin 3) (ξ : Noise3) : ℝ :=
  ∑ k : Fin (2^m), term m k a b ξ

theorem term_independent (m : ℕ)
    (hind : IndepFun (detailCoordinates m) (fun ξ => chord m (seriesPath ξ)) noise3Law)
    (k : Fin (2^m)) (a b : Fin 3) :
    IndepFun (fun ξ => detailCoordinates m ξ k a)
      (fun ξ => chord m (seriesPath ξ) k b) noise3Law :=
  hind.comp (φ := fun v : Fin (2^m) → R3 => v k a)
    (ψ := fun v : Fin (2^m) → R3 => v k b) (by fun_prop) (by fun_prop)

theorem term_memLp (m : ℕ)
    (hind : IndepFun (detailCoordinates m) (fun ξ => chord m (seriesPath ξ)) noise3Law)
    (mom : WienerChordMomentsStatement) (k : Fin (2^m)) (a b : Fin 3) :
    MemLp (term m k a b) 2 noise3Law :=
  independent_memLp_mul (term_independent m hind k a b)
    (coefficient_memLp (.inr ⟨m,k⟩) a) ((mom m k).1.eval_piLp b)

theorem term_mean (m : ℕ)
    (hind : IndepFun (detailCoordinates m) (fun ξ => chord m (seriesPath ξ)) noise3Law)
    (mom : WienerChordMomentsStatement) (k : Fin (2^m)) (a b : Fin 3) :
    (∫ ξ, term m k a b ξ ∂noise3Law) = 0 := by
  have h := (term_independent m hind k a b).integral_fun_mul_eq_mul_integral
    (coefficient_memLp (.inr ⟨m,k⟩) a).aestronglyMeasurable
    ((mom m k).1.eval_piLp b).aestronglyMeasurable
  change (∫ ξ, term m k a b ξ ∂noise3Law) =
    (∫ ξ, coefficient ξ (.inr ⟨m,k⟩) a ∂noise3Law) * _ at h
  simpa only [coefficient_mean, zero_mul] using h

theorem term_pair (m : ℕ)
    (hind : IndepFun (detailCoordinates m) (fun ξ => chord m (seriesPath ξ)) noise3Law)
    (mom : WienerChordMomentsStatement) (k l : Fin (2^m)) (a b c d : Fin 3) :
    (∫ ξ, term m k a b ξ * term m l c d ξ ∂noise3Law) =
      if k = l then (1/2 : ℝ)^m * delta a c * delta b d else 0 := by
  classical
  calc
    _ = ∫ ξ, (detailCoordinates m ξ k a * detailCoordinates m ξ l c) *
        (chord m (seriesPath ξ) k b * chord m (seriesPath ξ) l d) ∂noise3Law := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => by unfold term; ring
    _ = (∫ ξ, detailCoordinates m ξ k a * detailCoordinates m ξ l c ∂noise3Law) *
        (∫ ξ, chord m (seriesPath ξ) k b * chord m (seriesPath ξ) l d ∂noise3Law) :=
      (hind.comp (φ := fun v : Fin (2^m) → R3 => v k a * v l c)
        (ψ := fun v : Fin (2^m) → R3 => v k b * v l d)
        (by fun_prop) (by fun_prop)).integral_fun_mul_eq_mul_integral
          ((coefficient_memLp (.inr ⟨m,k⟩) a).aestronglyMeasurable.mul
            (coefficient_memLp (.inr ⟨m,l⟩) c).aestronglyMeasurable)
          (((mom m k).1.eval_piLp b).aestronglyMeasurable.mul
            ((mom m l).1.eval_piLp d).aestronglyMeasurable)
    _ = _ := by
      rw [detail_second]
      by_cases h : k = l
      · subst l
        rw [ite_eq_left rfl, (mom m k).2 b d, ite_eq_left rfl]
        ring
      · simp only [ite_eq_right h, zero_mul]

theorem termSum_memLp (m : ℕ)
    (hind : IndepFun (detailCoordinates m) (fun ξ => chord m (seriesPath ξ)) noise3Law)
    (mom : WienerChordMomentsStatement) (a b : Fin 3) :
    MemLp (termSum m a b) 2 noise3Law :=
  memLp_finsetSum Finset.univ (fun k _ => term_memLp m hind mom k a b)

theorem termSum_mean (m : ℕ)
    (hind : IndepFun (detailCoordinates m) (fun ξ => chord m (seriesPath ξ)) noise3Law)
    (mom : WienerChordMomentsStatement) (a b : Fin 3) :
    (∫ ξ, termSum m a b ξ ∂noise3Law) = 0 := by
  let := noise3_probability
  unfold termSum
  rw [integral_finsetSum _ (fun k _ => (term_memLp m hind mom k a b).integrable (by norm_num))]
  simp only [term_mean m hind mom, Finset.sum_const_zero]

theorem termSum_pair (m : ℕ)
    (hind : IndepFun (detailCoordinates m) (fun ξ => chord m (seriesPath ξ)) noise3Law)
    (mom : WienerChordMomentsStatement) (a b c d : Fin 3) :
    (∫ ξ, termSum m a b ξ * termSum m c d ξ ∂noise3Law) = delta a c * delta b d := by
  classical
  unfold termSum
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ
    (f := fun k ξ => ∑ l : Fin (2^m), term m k a b ξ * term m l c d ξ)
    (fun k _ => integrable_finsetSum Finset.univ (fun l _ =>
      (term_memLp m hind mom k a b).integrable_mul (term_memLp m hind mom l c d)))]
  have hinner (k : Fin (2^m)) :
      (∫ ξ, ∑ l : Fin (2^m), term m k a b ξ * term m l c d ξ ∂noise3Law) =
        ∑ l : Fin (2^m), ∫ ξ, term m k a b ξ * term m l c d ξ ∂noise3Law :=
    integral_finsetSum Finset.univ (f := fun l ξ => term m k a b ξ * term m l c d ξ)
      (fun l _ => (term_memLp m hind mom k a b).integrable_mul (term_memLp m hind mom l c d))
  simp_rw [hinner]
  simp_rw [term_pair m hind mom]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hs : (2 : ℝ)^m * (1/2 : ℝ)^m = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((2 : ℝ)^m * (1/2 : ℝ)^m) * (delta a c * delta b d) := by ring
    _ = _ := by rw [hs, one_mul]

theorem integral_sub_mul_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g u v : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, (f x - g x) * (u x - v x) ∂μ) =
      ((∫ x, f x * u x ∂μ) - ∫ x, f x * v x ∂μ) -
        ((∫ x, g x * u x ∂μ) - ∫ x, g x * v x ∂μ) := by
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub (f := fun x => f x * u x - f x * v x)
    (g := fun x => g x * u x - g x * v x)
    ((hf.integrable_mul hu).sub (hf.integrable_mul hv))
    ((hg.integrable_mul hu).sub (hg.integrable_mul hv)),
    integral_sub (f := fun x => f x * u x) (g := fun x => f x * v x)
      (hf.integrable_mul hu) (hf.integrable_mul hv),
    integral_sub (f := fun x => g x * u x) (g := fun x => g x * v x)
      (hg.integrable_mul hu) (hg.integrable_mul hv)]

def crossSum (m : ℕ) (ξ : Noise3) : R3 :=
  ∑ k : Fin (2^m), cross3 (detailCoordinates m ξ k) (chord m (seriesPath ξ) k)

theorem crossSum_coordinate (m : ℕ) (i : Fin 3) (ξ : Noise3) :
    crossSum m ξ i = termSum m (i+1) (i+2) ξ - termSum m (i+2) (i+1) ξ := by
  fin_cases i <;>
    simp [crossSum, WithLp.ofLp_sum, cross3, crossProduct, termSum, term,
      Finset.sum_sub_distrib]

theorem crossSum_memLp (m : ℕ)
    (hind : IndepFun (detailCoordinates m) (fun ξ => chord m (seriesPath ξ)) noise3Law)
    (mom : WienerChordMomentsStatement) : MemLp (crossSum m) 2 noise3Law := by
  apply MemLp.of_eval_piLp
  intro i
  simp_rw [crossSum_coordinate]
  exact (termSum_memLp m hind mom (i+1) (i+2)).sub
    (termSum_memLp m hind mom (i+2) (i+1))

theorem crossSum_mean (m : ℕ)
    (hind : IndepFun (detailCoordinates m) (fun ξ => chord m (seriesPath ξ)) noise3Law)
    (mom : WienerChordMomentsStatement) : (∫ ξ, crossSum m ξ ∂noise3Law) = 0 := by
  let := noise3_probability
  ext i
  rw [eval_integral_piLp (fun j =>
    ((crossSum_memLp m hind mom).eval_piLp j).integrable (by norm_num))]
  change (∫ ξ, crossSum m ξ i ∂noise3Law) = 0
  simp_rw [crossSum_coordinate]
  rw [integral_sub ((termSum_memLp m hind mom (i+1) (i+2)).integrable (by norm_num))
    ((termSum_memLp m hind mom (i+2) (i+1)).integrable (by norm_num)),
    termSum_mean m hind mom, termSum_mean m hind mom, sub_self]

theorem crossSum_pair (m : ℕ)
    (hind : IndepFun (detailCoordinates m) (fun ξ => chord m (seriesPath ξ)) noise3Law)
    (mom : WienerChordMomentsStatement) (i j : Fin 3) :
    (∫ ξ, crossSum m ξ i * crossSum m ξ j ∂noise3Law) = 2 * delta i j := by
  simp_rw [crossSum_coordinate]
  rw [integral_sub_mul_sub (termSum_memLp m hind mom (i+1) (i+2))
    (termSum_memLp m hind mom (i+2) (i+1)) (termSum_memLp m hind mom (j+1) (j+2))
    (termSum_memLp m hind mom (j+2) (j+1))]
  simp_rw [termSum_pair m hind mom]
  fin_cases i <;> fin_cases j <;> norm_num [delta]

end SFLean.Full.W.ARW050
