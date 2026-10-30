module

public import SFLean.Full.Area.PartitionNodes
public import OAI.Analysis.HardSphere.Bridges.PartialIndex
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Covariance

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW019
open SFLean.Full.Defs.Paths SFLean.Full.Area

lemma noise_probability : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw
  infer_instance

lemma noise3_probability : IsProbabilityMeasure noise3Law := by
  let := noise_probability
  unfold noise3Law
  infer_instance

lemma measurable_seriesPath : Measurable seriesPath := by
  let F : (Fin 3 → C(Time, ℝ)) → Path := fun f =>
    ⟨fun t => WithLp.toLp 2 (fun i => f i t), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (Fin 3 → C(Time, ℝ)) × Time =>
      WithLp.toLp 2 (fun i => z.1 i z.2))
    fun_prop
  exact hF.measurable.comp (Measurable.of_eval fun i =>
    measurable_wienerPath.comp (measurable_pi_apply i))

lemma wiener3_probability : IsProbabilityMeasure wiener3 := by
  let := noise3_probability
  unfold wiener3
  infer_instance

lemma scalar_memLp (t : Time) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    MemLp (fun ξ => wienerPath ξ t) r noiseLaw :=
  (OAI.HardSphere.Wiener.path_eval_law t).hasGaussianLaw.memLp hr

lemma vector_memLp (t : Time) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    MemLp (fun ξ => seriesPath ξ t) r noise3Law := by
  let := noise_probability
  apply MemLp.of_eval_piLp
  intro i
  exact (scalar_memLp t hr).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin 3 => noiseLaw) i)

lemma eval_memLp (t : Time) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    MemLp (fun w : Path => w t) r wiener3 := by
  rw [wiener3, memLp_map_measure_iff
    (continuous_eval_const t : Continuous (fun w : Path => w t)).aestronglyMeasurable
    measurable_seriesPath.aemeasurable]
  exact vector_memLp t hr

lemma cross_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → R3} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun x => cross3 (f x) (g x)) 2 μ := by
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2*2 by norm_num, ENNReal.mul_inv,
      ← mul_add, ENNReal.inv_two_add_inv_two, mul_one] <;> norm_num⟩
  apply MemLp.of_eval_piLp
  intro c
  fin_cases c <;>
    simp only [cross3, cross_apply] <;>
    exact ((hf.eval_piLp _).mul (hg.eval_piLp _)).sub
      ((hf.eval_piLp _).mul (hg.eval_piLp _))

lemma partitionSum_memLp {n : ℕ} (p : Fin (n+1) → Time) (a : R3) :
    MemLp (partitionSum p a) 2 wiener3 := by
  let := wiener3_probability
  unfold partitionSum polygonSum
  exact (memLp_finsetSum _ (fun k _ =>
    cross_memLp ((eval_memLp _ (by norm_num)).sub (memLp_const a))
      ((eval_memLp _ (by norm_num)).sub (eval_memLp _ (by norm_num))))).const_smul (1/2 : ℝ)

lemma refinement_memLp {n m : ℕ} (p : Fin (n+1) → Time)
    (q : Fin (m+1) → Time) :
    MemLp (fun w => partitionSum q 0 w-partitionSum p 0 w) 2 wiener3 :=
  (partitionSum_memLp q 0).sub (partitionSum_memLp p 0)

lemma scalar_product (s t : Time) :
    (∫ ξ, wienerPath ξ s * wienerPath ξ t ∂noiseLaw) = min s.val t.val := by
  let := noise_probability
  have h : ProbabilityTheory.covariance (fun ξ => wienerPath ξ s)
      (fun ξ => wienerPath ξ t) noiseLaw = min s.val t.val :=
    OAI.HardSphere.Wiener.path_covariance s t
  rw [ProbabilityTheory.covariance_eq_sub (scalar_memLp s (by norm_num))
    (scalar_memLp t (by norm_num))] at h
  change (∫ ξ, wienerPath ξ s * wienerPath ξ t ∂noiseLaw) -
    (∫ ξ, OAI.HardSphere.Wiener.path ξ s ∂OAI.HardSphere.Wiener.law) *
      (∫ ξ, OAI.HardSphere.Wiener.path ξ t ∂OAI.HardSphere.Wiener.law) = _ at h
  rw [OAI.HardSphere.Wiener.path_mean,
    OAI.HardSphere.Wiener.path_mean] at h
  simpa using h

def scalarIncrement (s t : Time) (ξ : Noise) : ℝ :=
  wienerPath ξ t - wienerPath ξ s

lemma scalarIncrement_memLp (s t : Time) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    MemLp (scalarIncrement s t) r noiseLaw :=
  (scalar_memLp t hr).sub (scalar_memLp s hr)

lemma scalarIncrement_product (a b c d : Time) :
    (∫ ξ, scalarIncrement a b ξ * scalarIncrement c d ξ ∂noiseLaw) =
      min b.val d.val - min b.val c.val - min a.val d.val + min a.val c.val := by
  have hi (s t : Time) : Integrable (fun ξ => wienerPath ξ s * wienerPath ξ t) noiseLaw :=
    (scalar_memLp s (r := 2) (by norm_num)).integrable_mul
      (scalar_memLp t (r := 2) (by norm_num))
  simp only [scalarIncrement, sub_mul, mul_sub]
  have hh := integral_sub ((hi b d).sub (hi a d)) ((hi b c).sub (hi a c))
  simp only [Pi.sub_apply] at hh
  rw [hh]
  have h₁ := integral_sub (hi b d) (hi a d)
  have h₂ := integral_sub (hi b c) (hi a c)
  rw [h₁, h₂, scalar_product, scalar_product, scalar_product, scalar_product]
  ring

lemma coordinate_product (i j : Fin 3) (hij : i ≠ j)
    {f g : Noise → ℝ} (hf : AEStronglyMeasurable f noiseLaw)
    (hg : AEStronglyMeasurable g noiseLaw) :
    (∫ ξ : Noise3, f (ξ i) * g (ξ j) ∂noise3Law) =
      (∫ ξ, f ξ ∂noiseLaw) * (∫ ξ, g ξ ∂noiseLaw) := by
  let := noise_probability
  have h : ProbabilityTheory.IndepFun (fun ξ : Noise3 => ξ i)
      (fun ξ : Noise3 => ξ j) noise3Law :=
    (ProbabilityTheory.iIndepFun_pi (fun _ : Fin 3 => aemeasurable_id)).indepFun hij
  have hf' : AEMeasurable f (noise3Law.map (fun ξ => ξ i)) := by
    simpa only [noise3Law, (measurePreserving_eval (fun _ : Fin 3 => noiseLaw) i).map_eq]
      using hf.aemeasurable
  have hg' : AEMeasurable g (noise3Law.map (fun ξ => ξ j)) := by
    simpa only [noise3Law, (measurePreserving_eval (fun _ : Fin 3 => noiseLaw) j).map_eq]
      using hg.aemeasurable
  have hh := (h.comp₀ (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable hf' hg').integral_fun_mul_eq_mul_integral
    (hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 3 => noiseLaw) i))
    (hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 3 => noiseLaw) j))
  simpa only [Function.comp_apply, noise3Law,
    integral_comp_eval (μ := fun _ : Fin 3 => noiseLaw) (i := i) hf,
    integral_comp_eval (μ := fun _ : Fin 3 => noiseLaw) (i := j) hg] using hh

lemma four_product (i j : Fin 3) (hij : i ≠ j)
    {f g h k : Noise → ℝ} (hf : MemLp f 4 noiseLaw) (hg : MemLp g 4 noiseLaw)
    (hh : MemLp h 4 noiseLaw) (hk : MemLp k 4 noiseLaw) :
    (∫ ξ : Noise3, (f (ξ i)*g (ξ j))*(h (ξ i)*k (ξ j)) ∂noise3Law) =
      (∫ ξ, f ξ*h ξ ∂noiseLaw)*(∫ ξ, g ξ*k ξ ∂noiseLaw) := by
  calc
    _ = ∫ ξ : Noise3, (f (ξ i)*h (ξ i))*(g (ξ j)*k (ξ j)) ∂noise3Law := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => by ring
    _ = _ := coordinate_product i j hij (hf.aestronglyMeasurable.mul hh.aestronglyMeasurable)
      (hg.aestronglyMeasurable.mul hk.aestronglyMeasurable)

lemma skew_product (i j : Fin 3) (hij : i ≠ j)
    {f g h k : Noise → ℝ} (hf : MemLp f 4 noiseLaw) (hg : MemLp g 4 noiseLaw)
    (hh : MemLp h 4 noiseLaw) (hk : MemLp k 4 noiseLaw) :
    (∫ ξ : Noise3, (f (ξ i)*g (ξ j)-f (ξ j)*g (ξ i))*
      (h (ξ i)*k (ξ j)-h (ξ j)*k (ξ i)) ∂noise3Law) =
      2*((∫ ξ, f ξ*h ξ ∂noiseLaw)*(∫ ξ, g ξ*k ξ ∂noiseLaw)-
        (∫ ξ, f ξ*k ξ ∂noiseLaw)*(∫ ξ, g ξ*h ξ ∂noiseLaw)) := by
  let := noise_probability
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2*2 by norm_num, ENNReal.mul_inv,
      ← mul_add, ENNReal.inv_two_add_inv_two, mul_one] <;> norm_num⟩
  have lift {f : Noise → ℝ} (hf : MemLp f 4 noiseLaw) (i : Fin 3) :
      MemLp (fun ξ : Noise3 => f (ξ i)) 4 noise3Law :=
    hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 3 => noiseLaw) i)
  have hprod {f g h k : Noise → ℝ} (hf : MemLp f 4 noiseLaw) (hg : MemLp g 4 noiseLaw)
      (hh : MemLp h 4 noiseLaw) (hk : MemLp k 4 noiseLaw) (i j u v : Fin 3) :
      Integrable (fun ξ : Noise3 => (f (ξ i)*g (ξ j))*(h (ξ u)*k (ξ v))) noise3Law :=
    ((lift hf i).mul (lift hg j) : MemLp _ 2 noise3Law).integrable_mul
      ((lift hh u).mul (lift hk v) : MemLp _ 2 noise3Law)
  have heq (ξ : Noise3) :
      (f (ξ i)*g (ξ j)-f (ξ j)*g (ξ i))*(h (ξ i)*k (ξ j)-h (ξ j)*k (ξ i)) =
        (f (ξ i)*g (ξ j))*(h (ξ i)*k (ξ j))-
        (f (ξ i)*g (ξ j))*(k (ξ i)*h (ξ j))-
        (g (ξ i)*f (ξ j))*(h (ξ i)*k (ξ j))+
        (f (ξ j)*g (ξ i))*(h (ξ j)*k (ξ i)) := by ring
  simp_rw [heq]
  have hadd := integral_add
    (((hprod hf hg hh hk i j i j).sub (hprod hf hg hk hh i j i j)).sub
      (hprod hg hf hh hk i j i j)) (hprod hf hg hh hk j i j i)
  simp only [Pi.sub_apply] at hadd
  rw [hadd]
  have hsub := integral_sub ((hprod hf hg hh hk i j i j).sub (hprod hf hg hk hh i j i j))
    (hprod hg hf hh hk i j i j)
  simp only [Pi.sub_apply] at hsub
  rw [hsub]
  rw [integral_sub (hprod hf hg hh hk i j i j) (hprod hf hg hk hh i j i j)]
  rw [four_product i j hij hf hg hh hk, four_product i j hij hf hg hk hh,
    four_product i j hij hg hf hh hk, four_product j i hij.symm hf hg hh hk]
  ring

def incrementCov (a b c d : Time) : ℝ :=
  min b.val d.val - min b.val c.val - min a.val d.val + min a.val c.val

def incrementCross (a b c d : Time) (ξ : Noise3) : R3 :=
  cross3 (seriesPath ξ b-seriesPath ξ a) (seriesPath ξ d-seriesPath ξ c)

lemma incrementCross_memLp (a b c d : Time) :
    MemLp (incrementCross a b c d) 2 noise3Law :=
  cross_memLp ((vector_memLp _ (by norm_num)).sub (vector_memLp _ (by norm_num)))
    ((vector_memLp _ (by norm_num)).sub (vector_memLp _ (by norm_num)))

lemma incrementCross_product (a b c d u v x y : Time) (i : Fin 3) :
    (∫ ξ, incrementCross a b c d ξ i * incrementCross u v x y ξ i ∂noise3Law) =
      2*(incrementCov a b u v*incrementCov c d x y-
        incrementCov a b x y*incrementCov c d u v) := by
  have hs (i j : Fin 3) (hij : i ≠ j) := skew_product i j hij
    (scalarIncrement_memLp a b (r := 4) (by norm_num))
    (scalarIncrement_memLp c d (r := 4) (by norm_num))
    (scalarIncrement_memLp u v (r := 4) (by norm_num))
    (scalarIncrement_memLp x y (r := 4) (by norm_num))
  simp_rw [scalarIncrement_product] at hs
  fin_cases i
  · convert hs 1 2 (by decide) using 1 <;> rfl
  · convert hs 2 0 (by decide) using 1 <;> rfl
  · convert hs 0 1 (by decide) using 1 <;> rfl

lemma incrementCov_self (a b : Time) (hab : a ≤ b) :
    incrementCov a b a b = b.val-a.val := by
  have h : a.val ≤ b.val := hab
  simp only [incrementCov, min_self, min_eq_left h, min_eq_right h]
  ring

lemma incrementCov_disjoint (a b c d : Time) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) : incrementCov a b c d = 0 := by
  have hab : a.val ≤ b.val := hab
  have hbc : b.val ≤ c.val := hbc
  have hcd : c.val ≤ d.val := hcd
  simp only [incrementCov, min_eq_left (hab.trans (hbc.trans hcd)),
    min_eq_left (hab.trans hbc), min_eq_left (hbc.trans hcd), min_eq_left hbc]
  ring

lemma incrementTriangle_sq (a s t : Time) (has : a ≤ s) (hst : s ≤ t) (i : Fin 3) :
    (∫ ξ, (incrementCross a s s t ξ i)^2 ∂noise3Law) =
      2*(s.val-a.val)*(t.val-s.val) := by
  simp_rw [sq]
  rw [incrementCross_product, incrementCov_self _ _ has,
    incrementCov_self _ _ hst, incrementCov_disjoint _ _ _ _ has le_rfl hst]
  ring

lemma incrementTriangle_orthogonal (a s t a' s' t' : Time)
    (has : a ≤ s) (hst : s ≤ t) (_has' : a' ≤ s') (hst' : s' ≤ t')
    (htt' : t ≤ s') (i : Fin 3) :
    (∫ ξ, incrementCross a s s t ξ i * incrementCross a' s' s' t' ξ i
      ∂noise3Law) = 0 := by
  rw [incrementCross_product, incrementCov_disjoint _ _ _ _ hst htt' hst',
    incrementCov_disjoint _ _ _ _ has (hst.trans htt') hst']
  ring

lemma norm_sq_sum_integral {ι : Type*} [Fintype ι]
    (f : ι → Noise3 → R3) (hf : ∀ i, MemLp (f i) 2 noise3Law)
    (horth : ∀ i j, i ≠ j → ∀ c : Fin 3,
      (∫ ξ, f i ξ c*f j ξ c ∂noise3Law) = 0) :
    (∫ ξ, ‖∑ i, f i ξ‖^2 ∂noise3Law) =
      ∑ i, ∫ ξ, ‖f i ξ‖^2 ∂noise3Law := by
  classical
  have hs : MemLp (fun ξ => ∑ i, f i ξ) 2 noise3Law :=
    memLp_finsetSum _ (fun i _ => hf i)
  have happ (ξ : Noise3) (c : Fin 3) : (∑ i, f i ξ) c = ∑ i, f i ξ c :=
    map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) c) _ _
  have hcoord (c : Fin 3) :
      (∫ ξ, (∑ i, f i ξ c)^2 ∂noise3Law) =
        ∑ i, ∫ ξ, (f i ξ c)^2 ∂noise3Law := by
    have hpair (i j : ι) : Integrable (fun ξ => f i ξ c*f j ξ c) noise3Law :=
      ((hf i).eval_piLp c).integrable_mul ((hf j).eval_piLp c)
    simp_rw [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hpair i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hpair _ j)]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_eq_single i (fun j _ hji => horth i j hji.symm c) (by simp)
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun c _ => (hs.eval_piLp c).integrable_sq)]
  simp_rw [happ, hcoord]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact (integral_finsetSum _ (fun c _ => ((hf i).eval_piLp c).integrable_sq)).symm

end SFLean.Full.W.ARW019
