module

public import SFLean.Full.Thermal.Slab.TrajectoryTests

@[expose] public section

/-! Second split of the partition estimate and its exact temperature cancellation. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths

def finiteEta (k : KernelConstants) (q : Parameters) (E : Event) (lam : ℝ) (nstar : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (nstar+1), ((n:ℝ)+1)^3*eta k q E lam n
def ratioCost (k : KernelConstants) (q : Parameters) (E : Event) (lam C : ℝ)
    (A : Finset Site) : ℝ :=
  (beta q/delta q)*C*density q*A.card*weightedEta k q E lam +
    C*A.card*(heatCorrection q.geometry+q.T^(3/2:ℝ))*gapSum k q
def ColorFieldBoundStatement (_s : Spatial) (k : KernelConstants) (C0 : ℝ) : Prop :=
  ∀ q E lam A nstar, basicRanges q → A.Nonempty → 0 < lam →
    smallness k q E lam C0 → boundedField q.geometry (colorField k q E lam A nstar)
def FieldDerivativeStatement (q : Parameters) : Prop :=
  ∀ J, J ≤ q.N → ∀ W, boundedField q.geometry W →
    ∀ u ∈ Icc (0:ℝ) 1,
    Integrable (fun X => ∑ i : Fin J, W (X i)) (fieldEquilibrium q J (fun x => u*W x)) ∧
    HasDerivWithinAt (fun v => Real.log (fieldPartition q J (fun x => v*W x)).toReal)
      (beta q * ∫ X, ∑ i : Fin J, W (X i) ∂fieldEquilibrium q J (fun x => u*W x))
        (Icc 0 1) u
def OriginalFieldEstimateStatement (s : Spatial) (k : KernelConstants) (C C0 : ℝ) : Prop :=
  ∀ q E lam A nstar J, basicRanges q → J ≤ q.N → A.Nonempty → latticeSet q.geometry A →
    0 < lam → ThermalInputsStatement s k C q → smallness k q E lam C0 →
    fieldPartition q J (colorField k q E lam A nstar) ≤
      ENNReal.ofReal (Real.exp ((beta q/delta q)*C*density q*A.card*finiteEta k q E lam nstar))*
        partitionAt q.geometry J (radius q) (beta q)
def GapPaymentStatement (k : KernelConstants) (q : Parameters) (Cinc : ℝ) : Prop :=
  ∀ n : ℕ, Cinc*q.alpha+1 ≤ gap k q n/2 ∧ 1 ≤ beta q*gap k q n/2
def MarkedCanonicalPaymentStatement (k : KernelConstants) (q : Parameters) (Cinc : ℝ) : Prop :=
  ∀ (A : Finset Site) (n J : ℕ) (W : R3 → ℝ),
    boundedField q.geometry W → GapPaymentStatement k q Cinc →
    ENNReal.ofReal (Real.exp (beta q*Cinc*q.alpha*J))*
      idealCanonical q.geometry A n J (beta q) (gap k q n) W ≤
        idealCanonical q.geometry A n J (beta q) (gap k q n/2) (fun _ => 0)
def IdealGrandTraceStatement (q : Parameters) (k : KernelConstants) (C : ℝ) : Prop :=
  ∀ A n, A.Nonempty → latticeSet q.geometry A →
    1 ≤ beta q*gap k q n/2 →
    idealGrand k q A n ≤ ENNReal.ofReal (Real.exp
      (C*A.card*((n:ℝ)+1)^3*(heatCorrection q.geometry+q.T^(3/2:ℝ))*
        Real.exp (-(k.m0+n)/(2*delta q*q.T))))
def IdealGrandProductStatement (q : Parameters) (k : KernelConstants) (C : ℝ) : Prop :=
  ∀ A nstar, A.Nonempty → latticeSet q.geometry A →
    (∏ n : Fin (nstar+1), idealGrand k q A n) ≤ ENNReal.ofReal (Real.exp
      (C*A.card*(heatCorrection q.geometry+q.T^(3/2:ℝ))*gapSum k q))
def ColoredRatioStatement (s : Spatial) (k : KernelConstants) (C C0 : ℝ) : Prop :=
  ∀ q E lam A nstar, basicRanges q → alphaWindow s q → scaleRanges s q →
    k.floor q.t ≤ density q → A.Nonempty → latticeSet q.geometry A → 0 < lam →
    PositivePartitionStatement q → ThermalInputsStatement s k C q → smallness k q E lam C0 →
    coloredPartition k q E lam A nstar/partition q ≤
      ENNReal.ofReal (Real.exp (ratioCost k q E lam C A))
def PowerCancellationStatement (k : KernelConstants) (q : Parameters) (E : Event)
    (lam C : ℝ) (A : Finset Site) : Prop :=
  ENNReal.ofReal (Real.exp (ratioCost k q E lam C A))^(delta q*q.T) =
    ENNReal.ofReal (Real.exp (momentCost k q E lam C A))

theorem coloredPartitionEstimate_assembly (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (hratio : ColoredRatioStatement s k C C0)
    (hcancel : ∀ q E lam A, basicRanges q → PowerCancellationStatement k q E lam C A) :
    ColoredPartitionEstimateStatement s k C C0 := by
  intro q E lam A nstar hq ha hs hf hA hl hL hZ hthermal hsmall
  rw [← hcancel q E lam A hq]
  apply ENNReal.rpow_le_rpow (hratio q E lam A nstar hq ha hs hf hA hl hL hZ hthermal hsmall)
  rcases hq with ⟨hg, hN, hV, hD, halpha, hT, ht, ht1, hb⟩
  exact mul_nonneg (by unfold delta; positivity) hT.le

theorem gapPayment (s : Spatial) (k : KernelConstants) (q : Parameters) (Cinc : ℝ)
    (hk : 2 ≤ k.m0) (hC : 0 ≤ Cinc) (ha : alphaWindow s q)
    (hgap : Cinc*(2*s.alpha0)+1 ≤ k.m0/4) (ht : 0 < q.t) (ht1 : q.t ≤ 1)
    (_hT : 0 < q.T) (hb : delta q < beta q) : GapPaymentStatement k q Cinc := by
  intro n
  have hd : 0 < delta q := by unfold delta; positivity
  have hd2 : delta q ≤ 2 := by unfold delta; linarith
  have hnum : 0 ≤ k.m0+(n:ℝ) := by positivity
  have hbase : k.m0/4 ≤ gap k q n/2 := by
    unfold gap
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    apply (le_div_iff₀ hd).mpr
    nlinarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]
  constructor
  · have hca : Cinc*q.alpha ≤ Cinc*(2*s.alpha0) := mul_le_mul_of_nonneg_left ha.2 hC
    linarith
  · have hinv : 1 < beta q/delta q := (one_lt_div hd).mpr hb
    have hnum2 : 2 ≤ k.m0+(n:ℝ) := by linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]
    have hmul := mul_le_mul_of_nonneg_right hinv.le (by linarith : 0 ≤ (k.m0+(n:ℝ))/2)
    unfold gap
    nlinarith [show beta q*((k.m0+(n:ℝ))/delta q)/2 =
      (beta q/delta q)*((k.m0+(n:ℝ))/2) by ring]

theorem powerCancellation (k : KernelConstants) (q : Parameters) (E : Event)
    (lam C : ℝ) (A : Finset Site) (hT : 0 < q.T) (ht : 0 < q.t) :
    PowerCancellationStatement k q E lam C A := by
  have hd : 0 < delta q := by unfold delta; positivity
  unfold PowerCancellationStatement
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (mul_nonneg hd.le hT.le),
    ← Real.exp_mul]
  congr 2
  dsimp [ratioCost, momentCost, remainder, beta]
  field_simp [ne_of_gt hT, ne_of_gt hd]

end SFLean.Full.Thermal.Slab
