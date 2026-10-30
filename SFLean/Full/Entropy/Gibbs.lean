module

public import SFLean.Full.Entropy.Definitions
public import SFLean.Full.Entropy.Vendor.EntropyBounds

@[expose] public section

namespace SFLean.Full.Entropy
noncomputable section
open scoped BigOperators Topology
open Vendor.QuantumTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I J : Type*}

/-- [BEC] energy:113–146: finite energy controls entropy without assuming it finite. -/
def FiniteEnergyEntropyStatement [Nonempty J] (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ E) : Prop :=
  ∀ (e : J → ℝ) (β : ℝ), 0 < β → Summable (fun j => Real.exp (-β * e j)) →
  ∀ T : E →L[ℂ] E, Density a T → FiniteEnergy b e T →
    FiniteEntropy a T ∧ entropy a T ≤ β * energy b e T + Real.log (partition e β)

/-- [BEC] energy:140 and spatial:133: the finite-entropy Gibbs inequality. -/
def GibbsVariationalStatement [Nonempty J] (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ E) : Prop :=
  ∀ (e : J → ℝ) (β : ℝ), 0 < β → Summable (fun j => Real.exp (-β * e j)) →
  ∀ T : E →L[ℂ] E, Density a T → FiniteEntropy a T → FiniteEnergy b e T →
    -Real.log (partition e β) / β ≤ energy b e T - entropy a T / β

/-- Equality at the Gibbs state uses heat summability at half the inverse temperature. -/
def GibbsAttainmentStatement [Nonempty J] (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ E) : Prop :=
  ∀ (e : J → ℝ) (β m : ℝ), 0 < β → (∀ j, m ≤ e j) →
    Summable (fun j => Real.exp (-β * e j)) →
    Summable (fun j => Real.exp (-(β / 2) * e j)) →
    ∃ T : E →L[ℂ] E, Density a T ∧ GibbsSpectrum b e β T ∧
      FiniteEnergy b e T ∧ FiniteEntropy a T ∧
      energy b e T - entropy a T / β = -Real.log (partition e β) / β

/-- Scalar shift of the spectral partition sum; supports semibounded energies. -/
def HeatShiftStatement (e : J → ℝ) : Prop :=
  ∀ β m : ℝ, partition (fun j => e j - m) β = Real.exp (β * m) * partition e β

theorem heat_shift (e : J → ℝ) : HeatShiftStatement e := by
  intro β m
  simp only [partition, show ∀ j, -β * (e j - m) = β * m + -β * e j by intro j; ring,
    Real.exp_add, tsum_mul_left]

theorem partition_pos [Nonempty J] (e : J → ℝ) {β : ℝ}
    (h : Summable (fun j => Real.exp (-β * e j))) : 0 < partition e β := by
  simpa only [partition, heatPartition, neg_mul] using
    heatPartition_pos (fun j => β * e j) (by simpa only [neg_mul] using h)

theorem finite_energy_entropy [Nonempty J] (a : HilbertBasis I ℂ E)
    (b : HilbertBasis J ℂ E) : FiniteEnergyEntropyStatement a b := by
  intro e β hβ hh T hT hE
  have hb : HasSum (diagonal b T) 1 := hasSum_trace_basis a b hT.1 hT.2
  let u : J → ℝ := fun j => β * e j
  have hu : Summable (fun j => Real.exp (-u j)) := by simpa only [u, neg_mul] using hh
  have hcross : HasSum (fun j => diagonal b T j * (-Real.log (gibbsWeight u j)))
      (β * energy b e T + Real.log (partition e β)) := by
    have h := (hE.hasSum.mul_left β).add (hb.mul_right (Real.log (partition e β)))
    convert h using 1
    · funext j
      rw [log_gibbsWeight u hu]
      simp only [u, heatPartition, partition, neg_mul]
      ring
    · simp only [energy, one_mul]
  have hs := entropy_summable_and_le_crossEntropy (diagonal b T) (gibbsWeight u)
    (fun j => hT.1.re_inner_nonneg_right _) (gibbsWeight_pos u hu)
    hb (gibbsWeight_hasSum u hu) hcross.summable
  have hop := entropyOperator_positive hT.1 (norm_le_trace a hT.1 hT.2)
  have hle (j : J) : diagonal b (entropyOp T) j ≤ Real.negMulLog (diagonal b T j) :=
    entropyOperator_quadratic_le a hT.1 hT.2 (b j) (b.orthonormal.norm_eq_one j)
  have hfin : Summable (diagonal b (entropyOp T)) :=
    Summable.of_nonneg_of_le (fun j => hop.re_inner_nonneg_right _) hle hs.1
  have ha : HasSum (diagonal a (entropyOp T)) (∑' j, diagonal b (entropyOp T) j) :=
    hasSum_trace_basis b a hop hfin.hasSum
  refine ⟨ha.summable, ?_⟩
  change (∑' i, diagonal a (entropyOp T) i) ≤ _
  rw [ha.tsum_eq]
  exact (hfin.tsum_le_tsum hle hs.1).trans (hs.2.trans_eq hcross.tsum_eq)

theorem gibbs_variational [Nonempty J] (a : HilbertBasis I ℂ E)
    (b : HilbertBasis J ℂ E) : GibbsVariationalStatement a b := by
  intro e β hβ hh T hT hS hE
  have h := (finite_energy_entropy a b e β hβ hh T hT hE).2
  apply (div_le_iff₀ hβ).mpr
  have heq : (energy b e T - entropy a T / β) * β =
      β * energy b e T - entropy a T := by field_simp
  rw [heq]
  linarith

theorem gibbs_attainment [Nonempty J] (a : HilbertBasis I ℂ E)
    (b : HilbertBasis J ℂ E) : GibbsAttainmentStatement a b := by
  intro e β m hβ hm hh hhalf
  let u : J → ℝ := fun j => β * (e j - m)
  have he (j : J) : Real.exp (-u j) = Real.exp (β * m) * Real.exp (-β * e j) := by
    dsimp only [u]
    rw [show - (β * (e j - m)) = β * m + -β * e j by ring, Real.exp_add]
  have hu : Summable (fun j => Real.exp (-u j)) := by
    simpa only [he] using hh.mul_left (Real.exp (β * m))
  have hehalf (j : J) : Real.exp (-(1/2 : ℝ) * u j) =
      Real.exp (β / 2 * m) * Real.exp (-(β / 2) * e j) := by
    dsimp only [u]
    rw [show -(1/2 : ℝ) * (β * (e j - m)) = β / 2 * m + -(β / 2) * e j by ring,
      Real.exp_add]
  have huhalf : Summable (fun j => Real.exp (-(1/2 : ℝ) * u j)) := by
    simpa only [hehalf] using hhalf.mul_left (Real.exp (β / 2 * m))
  let T := spectralGibbs b u hu
  have hT : Density a T := ⟨spectralGibbs_positive b u hu, spectralGibbs_trace_one b u hu a⟩
  have ht : HasSum (diagonal b T) 1 := spectralGibbs_trace_one b u hu b
  have hZ : heatPartition u = Real.exp (β * m) * partition e β := by
    simp only [heatPartition, he, tsum_mul_left, partition]
  have hlog : Real.log (heatPartition u) = β * m + Real.log (partition e β) := by
    rw [hZ, Real.log_mul (Real.exp_ne_zero _) (partition_pos e hh).ne', Real.log_exp]
  have hweight (j : J) : gibbsWeight u j = Real.exp (-β * e j) / partition e β := by
    rw [gibbsWeight, he, hZ]
    exact mul_div_mul_left _ _ (Real.exp_ne_zero _)
  have hg : GibbsSpectrum b e β T := by
    intro j
    simpa only [hweight] using spectralGibbs_eigen b u hu j
  obtain ⟨hU, hS, hEq⟩ := spectral_gibbs_attains a b u
    (fun j => mul_nonneg hβ.le (sub_nonneg.mpr (hm j))) hu huhalf
  have hE : FiniteEnergy b e T := by
    have h := (hU.div_const β).add (ht.summable.mul_left m)
    apply h.congr
    intro j
    change u j * diagonal b T j / β + m * diagonal b T j = _
    dsimp [u]
    field_simp
    ring
  have hUeq : (∑' j, u j * diagonal b T j) = β * energy b e T - β * m := by
    have h := (hE.hasSum.mul_left β).sub (ht.mul_left (β * m))
    have heq : HasSum (fun j => u j * diagonal b T j) (β * energy b e T - β * m) := by
      convert h using 1
      · funext j; dsimp [u]; ring
      · simp only [mul_one, energy]
    exact heq.tsum_eq
  refine ⟨T, hT, hg, hE, hS, ?_⟩
  change (∑' j, u j * diagonal b T j) - entropy a T = -Real.log (heatPartition u) at hEq
  rw [hUeq, hlog] at hEq
  apply (eq_div_iff hβ.ne').mpr
  field_simp
  nlinarith

end
end SFLean.Full.Entropy
