module

public import SFLean.W.MGX066.TimeIntegral
public import SFLean.W.PATH012.Kernel
public import SFLean.W.SLW006.SplitTransfer

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX066
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem measurable_potential_average (p : Problem) (hp : Valid p) :
    Measurable (fun x : Paths.ContainerPath p.N =>
      ∫ u, p.potential (Paths.projectConfiguration p.N p.M (x u)) ∂timeLaw) := by
  letI := timeLaw_probability
  have hm : Measurable (fun z : Paths.ContainerPath p.N × Paths.Time =>
      p.potential (Paths.projectConfiguration p.N p.M (z.1 z.2))) := by
    apply hp.2.2.2.1.comp
    apply Continuous.measurable
    unfold Paths.projectConfiguration Paths.project
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_bridgeMultiplier (h1 : N1BorelStatement) (p : Problem)
    (hp : Valid p) (β : Duration) : Measurable (bridgeMultiplier p β) := by
  have hsurv : MeasurableSet {x : Paths.ContainerPath p.N | ∀ u,
      Paths.projectConfiguration p.N p.M (x u) ∈ p.domain} :=
    (survivalMeasurable p hp).preimage
      (SFLean.Full.W.PATH025.continuous_projectedPath p.N p.M).measurable
  have harea : Measurable (euclideanArea p.center : Paths.ContainerPath p.N → R3) := by
    apply Finset.measurable_sum
    intro i _
    apply (h1 p.center).1.comp
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : Paths.ContainerPath p.N × Paths.Time => z.1 z.2 i)
    fun_prop
  change Measurable (_ : Paths.ContainerPath p.N → ℂ)
  change Measurable ({x : Paths.ContainerPath p.N | ∀ u,
    Paths.projectConfiguration p.N p.M (x u) ∈ p.domain}.indicator (fun x =>
      Complex.exp (-Complex.I * (inner ℝ p.field (euclideanArea p.center x) : ℂ) -
        ((β.val * ∫ u, p.potential
          (Paths.projectConfiguration p.N p.M (x u)) ∂timeLaw : ℝ) : ℂ))))
  apply Measurable.indicator _ hsurv
  apply Complex.measurable_exp.comp
  exact (measurable_const.mul
    (Complex.measurable_ofReal.comp (measurable_const.inner harea))).sub
      (Complex.measurable_ofReal.comp
        (measurable_const.mul (measurable_potential_average p hp)))

theorem potential_average_bound (p : Problem) (hp : Valid p)
    (x : Paths.ContainerPath p.N) :
    |∫ u, p.potential (Paths.projectConfiguration p.N p.M (x u)) ∂timeLaw| ≤ p.bound := by
  letI := timeLaw_probability
  have h := norm_integral_le_of_norm_le_const (μ := timeLaw)
    (f := fun u => p.potential (Paths.projectConfiguration p.N p.M (x u)))
    (ae_of_all _ fun u => by simpa only [Real.norm_eq_abs] using hp.2.2.2.2.2.1 _)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h

theorem bridgeMultiplier_bound (p : Problem) (hp : Valid p) (β : Duration)
    (x : Paths.ContainerPath p.N) :
    ‖bridgeMultiplier p β x‖ ≤ Real.exp (β.val * p.bound) := by
  classical
  by_cases hx : ∀ u, Paths.projectConfiguration p.N p.M (x u) ∈ p.domain
  · rw [bridgeMultiplier, indicator_of_mem
      (show x ∈ {x : Paths.ContainerPath p.N | ∀ u,
        Paths.projectConfiguration p.N p.M (x u) ∈ p.domain} from hx), Complex.norm_exp]
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.I_re,
      Complex.ofReal_re, Complex.neg_im, Complex.I_im, Complex.ofReal_im,
      neg_zero, zero_mul, mul_zero, sub_zero, zero_sub]
    apply Real.exp_le_exp.mpr
    have h := (abs_le.mp (potential_average_bound p hp x)).1
    nlinarith [β.property]
  · simp only [bridgeMultiplier, indicator_of_notMem
      (show x ∉ {x : Paths.ContainerPath p.N | ∀ u,
        Paths.projectConfiguration p.N p.M (x u) ∈ p.domain} from hx), norm_zero]
    exact (Real.exp_pos _).le

theorem integrable_bridgeMultiplier (h1 : N1BorelStatement) (p : Problem)
    (hp : Valid p) (β : Duration) (X Y : Paths.Start p.N) :
    Integrable (bridgeMultiplier p β) (Paths.euclideanBridge p.N β X Y) := by
  letI := SFLean.Full.W.PATH012.euclideanBridge_finite p.N β X Y
  exact Integrable.of_bound (measurable_bridgeMultiplier h1 p hp β).aestronglyMeasurable
    (Real.exp (β.val*p.bound)) (ae_of_all _ (bridgeMultiplier_bound p hp β))

theorem piece_prefix (N : ℕ) (s t : Duration) (x : Paths.ContainerPath N) :
    piece x Paths.zeroTime (Paths.prefixTime s t Paths.oneTime) =
      (Paths.splitEuclidean N s t x).2.1 := by
  ext u i c
  change x (clampTime ((1-u.val)*Paths.zeroTime.val +
    u.val*(Paths.prefixTime s t Paths.oneTime).val)) i c =
      x (Paths.prefixTime s t u) i c
  have he : (1-u.val)*Paths.zeroTime.val +
      u.val*(Paths.prefixTime s t Paths.oneTime).val = (Paths.prefixTime s t u).val := by
    dsimp [Paths.zeroTime, Paths.oneTime, Paths.prefixTime]
    ring
  rw [he, clampTime_eq]

theorem piece_suffix (N : ℕ) (s t : Duration) (x : Paths.ContainerPath N) :
    piece x (Paths.prefixTime s t Paths.oneTime) Paths.oneTime =
      (Paths.splitEuclidean N s t x).2.2 := by
  ext u i c
  change x (clampTime ((1-u.val)*(Paths.prefixTime s t Paths.oneTime).val +
    u.val*Paths.oneTime.val)) i c = x (Paths.suffixTime s t u) i c
  have he : (1-u.val)*(Paths.prefixTime s t Paths.oneTime).val +
      u.val*Paths.oneTime.val = (Paths.suffixTime s t u).val := by
    dsimp [Paths.oneTime, Paths.prefixTime, Paths.suffixTime]
    field_simp [(add_pos s.property t.property).ne']
    ring
  rw [he, clampTime_eq]

theorem split_survival (p : Problem) (s t : Duration) (x : Paths.ContainerPath p.N) :
    (∀ u, Paths.projectConfiguration p.N p.M (x u) ∈ p.domain) ↔
      (∀ u, Paths.projectConfiguration p.N p.M ((Paths.splitEuclidean p.N s t x).2.1 u)
        ∈ p.domain) ∧
      (∀ u, Paths.projectConfiguration p.N p.M ((Paths.splitEuclidean p.N s t x).2.2 u)
        ∈ p.domain) := by
  constructor
  · exact fun h => ⟨fun u => h _, fun u => h _⟩
  · rintro ⟨h₁,h₂⟩ u
    rcases SFLean.Full.W.SLW006.time_covered_by_split s t u with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · exact h₁ v
    · exact h₂ v

theorem bridgeMultiplier_split (p : Problem) (hp : Valid p) (s t : Duration)
    (x : Paths.ContainerPath p.N)
    (harea : euclideanArea p.center x =
      euclideanArea p.center (Paths.splitEuclidean p.N s t x).2.1 +
      euclideanArea p.center (Paths.splitEuclidean p.N s t x).2.2) :
    bridgeMultiplier p (Paths.addDuration s t) x =
      bridgeMultiplier p s (Paths.splitEuclidean p.N s t x).2.1 *
      bridgeMultiplier p t (Paths.splitEuclidean p.N s t x).2.2 := by
  classical
  let f : Paths.Time → ℝ := fun u => p.potential
    (Paths.projectConfiguration p.N p.M (x u))
  have hf : Measurable f := hp.2.2.2.1.comp (by
    apply Continuous.measurable
    unfold Paths.projectConfiguration Paths.project
    fun_prop)
  have hpot := time_integral_split s t f hf p.bound
    (fun u => by simpa only [Real.norm_eq_abs] using hp.2.2.2.2.2.1 _)
  by_cases hx : ∀ u, Paths.projectConfiguration p.N p.M (x u) ∈ p.domain
  · obtain ⟨h₁,h₂⟩ := (split_survival p s t x).1 hx
    simp only [bridgeMultiplier, Set.indicator, mem_setOf_eq, hx, h₁, h₂, forall_const,
      if_true, Paths.addDuration]
    change Complex.exp (-Complex.I * (inner ℝ p.field (euclideanArea p.center x) : ℂ) -
      (((s.val+t.val) * ∫ u, f u ∂timeLaw : ℝ) : ℂ)) = _
    simp only [Paths.area, euclideanArea] at harea ⊢
    rw [← Complex.exp_add, harea, inner_add_right]
    congr 1
    push_cast
    have hc := congrArg (fun r : ℝ => (r : ℂ)) hpot
    dsimp [f, Paths.splitEuclidean] at hc ⊢
    push_cast at hc
    rw [mul_add]
    linear_combination -hc
  · have hn : ¬ ((∀ u, Paths.projectConfiguration p.N p.M
        ((Paths.splitEuclidean p.N s t x).2.1 u) ∈ p.domain) ∧
      (∀ u, Paths.projectConfiguration p.N p.M
        ((Paths.splitEuclidean p.N s t x).2.2 u) ∈ p.domain)) :=
      fun h => hx ((split_survival p s t x).2 h)
    simp only [bridgeMultiplier, Set.indicator, mem_setOf_eq, hx, if_false]
    by_cases h₁ : ∀ u, Paths.projectConfiguration p.N p.M
        ((Paths.splitEuclidean p.N s t x).2.1 u) ∈ p.domain
    · have h₂ : ¬ ∀ u, Paths.projectConfiguration p.N p.M
          ((Paths.splitEuclidean p.N s t x).2.2 u) ∈ p.domain := fun h₂ => hn ⟨h₁,h₂⟩
      simp only [h₁, h₂, forall_const, if_true, if_false, mul_zero]
    · simp only [h₁, forall_const, if_false, zero_mul]

theorem ae_bridgeMultiplier_split (h5 : N5BridgeAdditivityStatement)
    (p : Problem) (hp : Valid p) (s t : Duration) (X Y : Paths.Start p.N) :
    ∀ᵐ x ∂Paths.euclideanBridge p.N (Paths.addDuration s t) X Y,
      bridgeMultiplier p (Paths.addDuration s t) x =
        bridgeMultiplier p s (Paths.splitEuclidean p.N s t x).2.1 *
        bridgeMultiplier p t (Paths.splitEuclidean p.N s t x).2.2 := by
  have hpos : 0 < (Paths.prefixTime s t Paths.oneTime).val := by
    dsimp [Paths.prefixTime, Paths.oneTime]
    exact mul_pos (div_pos s.property (add_pos s.property t.property)) zero_lt_one
  have hlt : (Paths.prefixTime s t Paths.oneTime).val < 1 := by
    dsimp [Paths.prefixTime, Paths.oneTime]
    rw [mul_one, div_lt_one (add_pos s.property t.property)]
    linarith [t.property]
  have hn : ∀ᵐ x ∂Paths.normalizedEuclideanBridge p.N (Paths.addDuration s t) X Y,
      bridgeMultiplier p (Paths.addDuration s t) x =
        bridgeMultiplier p s (Paths.splitEuclidean p.N s t x).2.1 *
        bridgeMultiplier p t (Paths.splitEuclidean p.N s t x).2.2 := by
    filter_upwards [h5 p.N (Paths.addDuration s t) X Y p.center
      (Paths.prefixTime s t Paths.oneTime) hpos hlt] with x hx
    apply bridgeMultiplier_split p hp s t x
    simpa only [piece_prefix, piece_suffix] using hx.2
  exact Measure.ae_smul_measure hn (Paths.endpointWeight p.N (Paths.addDuration s t) X Y)

end SFLean.Full.W.MGX066
