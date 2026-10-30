module

public import SFLean.Full.Winding.ShearNodes
public import SFLean.Proofs.Normal.Scalar
public import SFLean.Proofs.Normal.TailsAndPz
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section

/-! Signed symmetries and scalar consequences. The scalar analytic estimates
are reused from the frozen L4 proofs on their actual, named probability law.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.Winding
open SFLean.Full.Defs.Paths

def signedEuclideanPath (N : ℕ) (S : SignedPermutation) (x : ContainerPath N) : ContainerPath N :=
  ⟨fun t i => signedAction S (x t i), by unfold signedAction; fun_prop⟩
def signedTorusPoint (L : Length) (S : SignedPermutation) (x : Torus L) : Torus L :=
  fun c => if S.2 c then -x (S.1 c) else x (S.1 c)
def signedSample (N : ℕ) (L : Length) (S : SignedPermutation) (s : Sample N L) : Sample N L :=
  (s.1, ⟨fun t i => signedTorusPoint L S (s.2 t i), by
    apply continuous_pi; intro i
    apply continuous_pi; intro c
    unfold signedTorusPoint
    split_ifs <;> fun_prop⟩)
def SignedBridgeStatement : Prop :=
  ∀ (N : ℕ) (β : Duration) (S : SignedPermutation) (X Y : Start N),
    (euclideanBridge N β X Y).map (signedEuclideanPath N S) =
      euclideanBridge N β (fun i => signedAction S (X i)) (fun i => signedAction S (Y i))
def SignedRawLawStatement : Prop :=
  SignedBridgeStatement → BridgeRepresentativeStatement → DomainMeasurableStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (S : SignedPermutation),
    (rawBose N L a β).map (signedSample N L S) = rawBose N L a β
def WindingSignedStatement : Prop :=
  LiftExistsStatement → LiftDisplacementUniqueStatement →
  ∀ (N : ℕ) (L : Length) (S : SignedPermutation) (s : Sample N L),
    winding N L (signedSample N L S s) = signedAction S (winding N L s)
def SignedWindingLawStatement : Prop :=
  SignedBridgeStatement → BridgeRepresentativeStatement → DomainMeasurableStatement →
  SignedRawLawStatement → LiftExistsStatement → LiftDisplacementUniqueStatement →
  WindingSignedStatement → LiftDisplacementMeasurableStatement → WindingMeasurableStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (S : SignedPermutation),
    (windingLaw N L a β).map (signedAction S) = windingLaw N L a β
def SymmetryMomentsStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration),
    IsProbabilityMeasure (bose N L a β) → Measurable (winding N L) →
    MemLp (winding N L) 2 (bose N L a β) →
    (∀ S : SignedPermutation,
      (windingLaw N L a β).map (signedAction S) = windingLaw N L a β) →
    SymmetryConclusion N L a β
def DirectionalSecondMomentStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration), Regularity N L a β →
    SymmetryConclusion N L a β → ∀ u : R3,
    (∫ s, directional N L u s ^ 2 ∂bose N L a β) =
      variance (bose N L a β) (fun s => winding N L s 0) * ‖u‖ ^ 2

theorem sigmaSq_pos (N : ℕ) (L : Length) (β : Duration) (hN : 1 ≤ N) :
    0 < sigmaSq N L β := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  exact div_pos (mul_pos (mul_pos (by norm_num) β.property) hNr) (sq_pos_of_pos L.property)

/-- A concrete vector bound gives every directional scalar sub-Gaussian law. -/
theorem directional_subgaussian (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (hp : IsProbabilityMeasure (bose N L a β)) (hW : Measurable (winding N L))
    (hmgf : ∀ t : R3, laplace (bose N L a β) (winding N L) t ≤ gaussianBound N L β t)
    (u : R3) : ProbabilityTheory.HasSubgaussianMGF (directional N L u)
      (Real.toNNReal (sigmaSq N L β * ‖u‖ ^ 2)) (bose N L a β) := by
  let := hp
  have hβ := β.property
  have hL := L.property
  have hn : 0 ≤ sigmaSq N L β * ‖u‖ ^ 2 := by unfold sigmaSq; positivity
  apply SFLean.Normal.Scalar.hasSubgaussianMGF_of_lintegral
    (measurable_const.inner hW) _
  intro s
  have he : β.val * N * ‖s • u‖ ^ 2 / L.val ^ 2 =
      (Real.toNNReal (sigmaSq N L β * ‖u‖ ^ 2) : ℝ) * s ^ 2 / 2 := by
    rw [Real.coe_toNNReal _ hn, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    unfold sigmaSq
    ring
  simpa only [laplace, gaussianBound, real_inner_smul_left, directional, he] using hmgf (s • u)

/-- Square integrability is derived from the MGF estimate, rather than supplied. -/
theorem winding_memLp (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (hp : IsProbabilityMeasure (bose N L a β)) (hW : Measurable (winding N L))
    (hmgf : ∀ t : R3, laplace (bose N L a β) (winding N L) t ≤ gaussianBound N L β t) :
    MemLp (winding N L) 2 (bose N L a β) := by
  apply MemLp.of_eval_piLp
  intro i
  have h := (directional_subgaussian N L a β hp hW hmgf (PiLp.single 2 i 1)).memLp 2
  change MemLp (fun s => inner ℝ (EuclideanSpace.single i 1) (winding N L s)) 2 _ at h
  simpa only [EuclideanSpace.inner_single_left, conj_trivial, one_mul] using h

/-- The variance bound follows from the proved scalar second-moment estimate. -/
theorem variance_of_laplace (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (hp : IsProbabilityMeasure (bose N L a β)) (hW : Measurable (winding N L))
    (hmgf : ∀ t : R3, laplace (bose N L a β) (winding N L) t ≤ gaussianBound N L β t) :
    VarianceConclusion N L a β := by
  let := hp
  intro u
  have hsub := directional_subgaussian N L a β hp hW hmgf u
  have hβ := β.property
  have hL := L.property
  have hn : 0 ≤ sigmaSq N L β * ‖u‖ ^ 2 := by unfold sigmaSq; positivity
  refine ⟨hsub.memLp 2, ?_⟩
  exact (ProbabilityTheory.variance_le_expectation_sq (hsub.memLp 2).aestronglyMeasurable).trans
    (by simpa only [Real.coe_toNNReal _ hn, Pi.pow_apply] using SFLean.Normal.Scalar.second_moment_le hsub)

/-- Corollary 3.11 is proved from the assembled physical theorem and isotropic second moments. -/
theorem assemble_tails (hmain : ThmIdSubgaussianStatement)
    (hsecond : DirectionalSecondMomentStatement) : CorIdTailsStatement := by
  intro N L a β hstd u hu
  obtain ⟨hreg, hover, hlap, hsym, hvar⟩ := hmain N L a β hstd
  let := hreg.2.2.1
  have hspos := sigmaSq_pos N L β hstd.1
  have hsub := directional_subgaussian N L a β hreg.2.2.1 hreg.2.2.2.1
    (fun t => (hlap t).2.2.1) u
  have hproxy : sigmaSq N L β * ‖u‖ ^ 2 = sigmaSq N L β := by rw [hu]; ring
  simp only [hproxy] at hsub
  have hscalar : Measurable (directional N L u) := measurable_const.inner hreg.2.2.2.1
  have htail (r : ℝ) (hr : 0 ≤ r) := SFLean.Normal.Scalar.tail_abs hsub hr
  have hmom (p : ℝ) (hp : 0 < p) := SFLean.Normal.Scalar.moment_le hscalar hsub
    (by simpa using hspos) hp
  have hfour : (∫⁻ s, ENNReal.ofReal (directional N L u s ^ 4) ∂bose N L a β) ≤
      ENNReal.ofReal (16 * sigmaSq N L β ^ 2) := by
    have h := hmom 4 (by norm_num)
    have hg : Real.Gamma 2 = 1 := by
      simp
    simpa only [Real.toNNReal_of_nonneg hspos.le, NNReal.coe_mk,
      show (4 : ℝ) / 2 = 2 by norm_num, Real.rpow_ofNat,
      Real.rpow_two, hg, pow_abs, abs_of_nonneg (by positivity : 0 ≤ directional N L u _ ^ 4), mul_one,
      show ∀ x : ℝ, 4 * (2 * x) ^ 2 = 16 * x ^ 2 by intro x; ring] using h
  refine ⟨?_, ?_, hfour, ?_⟩
  · intro r hr
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.coe_toNNReal _ hspos.le] using htail r hr)
  · intro p hp
    exact by simpa only [absMoment, Real.coe_toNNReal _ hspos.le] using hmom p hp
  · intro v hv hvbound
    have hsq := hsecond N L a β hreg hsym u
    rw [hu, one_pow, mul_one] at hsq
    have hlow := SFLean.Normal.TailsAndPz.lower_tail hscalar (hsub.memLp 2).integrable_sq
      hspos hv (hsq ▸ hvbound) hfour
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hlow

end SFLean.Full.Winding
