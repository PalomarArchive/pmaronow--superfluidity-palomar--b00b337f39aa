module

public import SFLean.Full.Normal.TrialNodes
public import OAI.Analysis.HardSphere.Geometry.CoordinateLine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX026

open SFLean.Full.Operators SFLean.Full.Normal

theorem circleLaw_eq_donor (L : Length) :
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  change (Measure.map (fun x : ℝ => (x : AddCircle L.val))
    ((MeasureSpace.volume : Measure ℝ).restrict (Ico 0 L.val))) = _
  rw [restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_eq_donor (n : ℕ) (L : Length) :
    torusLaw n L = (MeasureSpace.volume : Measure (Configuration n L)) := by
  simp only [torusLaw, circleLaw_eq_donor]
  rfl

theorem torusLaw_finite (n : ℕ) (L : Length) : IsFiniteMeasure (torusLaw n L) := by
  rw [torusLaw_eq_donor]
  infer_instance

def continuousTestL2 (n : ℕ) (L : Length) :
    C(Configuration n L, ℂ) →L[ℂ] TorusL2 n L :=
  @ContinuousMap.toLp _ _ _ 2 _ _ Pi.borelSpace _ _ _ (torusLaw_finite n L) ℂ _ _ _ _

theorem smoothTests_dense (n : ℕ) (L : Length) :
    DenseRange (fun τ : OAI.HardSphere.smoothAlgebra n L =>
      continuousTestL2 n L τ.val) := by
  have hd : ∀ (μ : Measure (Configuration n L)) (hfin : IsFiniteMeasure μ),
      μ = (MeasureSpace.volume : Measure (Configuration n L)) →
      DenseRange (fun τ : OAI.HardSphere.smoothAlgebra n L =>
        @ContinuousMap.toLp _ _ _ 2 μ _ Pi.borelSpace _ _ _ hfin ℂ _ _ _ _ τ.val) := by
    intro μ hfin hμ
    subst μ
    exact OAI.HardSphere.smoothAlgebra_toLp_dense n L
  exact hd _ _ (torusLaw_eq_donor n L)

theorem smoothTest_inner {n : ℕ} {L : Length}
    (τ : OAI.HardSphere.smoothAlgebra n L) (g : TorusL2 n L) :
    inner ℂ (continuousTestL2 n L τ.val) g =
      ∫ Z, g Z * star (τ.val Z) ∂torusLaw n L := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have he : continuousTestL2 n L τ.val =ᵐ[torusLaw n L] τ.val :=
    @ContinuousMap.coeFn_toLp _ _ _ 2 (torusLaw n L) _ Pi.borelSpace _ _ _
      (torusLaw_finite n L) ℂ _ _ _ _ τ.val
  filter_upwards [he] with Z hZ
  rw [hZ, RCLike.inner_apply]
  rfl

theorem WeakGradientUniqueStatement_holds : WeakGradientUniqueStatement := by
  intro n L f g h hg hh
  funext p
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine (smoothTests_dense n L).induction_on
    (p := fun w => inner ℂ w (g p - h p) = 0) (g p - h p)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_
  intro τ
  have hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift n => star (τ.val (project n L Y))) :=
    Complex.conjCLE.contDiff.comp τ.property
  have hi := (hg.2 (fun Z => star (τ.val Z)) hτ p).2.2.symm.trans
    (hh.2 (fun Z => star (τ.val Z)) hτ p).2.2
  have he : (∫ Z, g p Z * star (τ.val Z) ∂torusLaw n L) =
      ∫ Z, h p Z * star (τ.val Z) ∂torusLaw n L := neg_injective hi
  rw [inner_sub_right, smoothTest_inner, smoothTest_inner, he, sub_self]

theorem hasWeakGradient_selected {n : ℕ} {L : Length}
    {f : Configuration n L → ℂ} {g : Direction n → TorusL2 n L}
    (hg : HasWeakGradient n L f g) :
    HasWeakGradient n L f (weakGradient n L f) := by
  exact Classical.epsilon_spec ⟨g, hg⟩

theorem weakGradient_eq {n : ℕ} {L : Length}
    {f : Configuration n L → ℂ} {g : Direction n → TorusL2 n L}
    (hg : HasWeakGradient n L f g) : weakGradient n L f = g := by
  exact WeakGradientUniqueStatement_holds n L f _ g
    (hasWeakGradient_selected hg) hg

theorem continuous_memLp {n : ℕ} {L : Length}
    {f : Configuration n L → ℂ} (hf : Continuous f)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : MemLp f p (torusLaw n L) := by
  exact @ContinuousMap.memLp _ _ _ p (torusLaw n L) _ Pi.borelSpace _ _ _
    (torusLaw_finite n L) _ ℂ _ _ ⟨f, hf⟩

theorem asL2_eq_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : asL2 μ f = hf.toLp f := by
  simp only [asL2, dite_eq_left hf]

theorem asL2_coeFn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : asL2 μ f =ᵐ[μ] f := by
  rw [asL2_eq_toLp hf]
  exact hf.coeFn_toLp

theorem hasWeakGradient_mul_smooth {n : ℕ} {L : Length}
    {f ψ : Configuration n L → ℂ} {g : Direction n → TorusL2 n L}
    (hf : HasWeakGradient n L f g)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift n => ψ (project n L Y))) :
    HasWeakGradient n L (fun Z => f Z * ψ Z)
      (fun q => asL2 (torusLaw n L)
        (fun Z => ψ Z * g q Z + f Z * torusDerivative n L ψ q Z)) := by
  have hψtop : MemLp ψ ⊤ (torusLaw n L) :=
    continuous_memLp (OAI.HardSphere.continuous_of_continuous_lift hψ.continuous) ⊤
  have hψd (q : Direction n) : MemLp (torusDerivative n L ψ q) ⊤ (torusLaw n L) :=
    continuous_memLp (OAI.HardSphere.continuous_coordDerivative hψ q) ⊤
  have h0 : MemLp (fun Z => f Z * ψ Z) 2 (torusLaw n L) := hf.1.mul hψtop
  have h1 (q : Direction n) :
      MemLp (fun Z => ψ Z * g q Z + f Z * torusDerivative n L ψ q Z)
        2 (torusLaw n L) :=
    (hψtop.mul (Lp.memLp (g q))).add (hf.1.mul (hψd q))
  refine ⟨h0, ?_⟩
  intro τ hτ q
  have hτ2 : MemLp τ 2 (torusLaw n L) :=
    continuous_memLp (OAI.HardSphere.continuous_of_continuous_lift hτ.continuous) 2
  have hdτ2 : MemLp (torusDerivative n L τ q) 2 (torusLaw n L) :=
    continuous_memLp (OAI.HardSphere.continuous_coordDerivative hτ q) 2
  have hi0 : Integrable (fun Z => (f Z * ψ Z) * torusDerivative n L τ q Z)
      (torusLaw n L) := h0.integrable_mul hdτ2
  have hi1 : Integrable (fun Z => (f Z * torusDerivative n L ψ q Z) * τ Z)
      (torusLaw n L) := (hf.1.mul (r := 2) (hψd q)).integrable_mul hτ2
  have hi2 : Integrable (fun Z => (ψ Z * g q Z) * τ Z)
      (torusLaw n L) := (hψtop.mul (r := 2) (Lp.memLp (g q))).integrable_mul hτ2
  have hc := asL2_coeFn (h1 q)
  have hi3 : Integrable (fun Z =>
      asL2 (torusLaw n L) (fun Z => ψ Z * g q Z + f Z * torusDerivative n L ψ q Z) Z * τ Z)
      (torusLaw n L) := (Lp.memLp _).integrable_mul hτ2
  refine ⟨hi0, hi3, ?_⟩
  have hd : torusDerivative n L (fun Z => ψ Z * τ Z) q =
      fun Z => ψ Z * torusDerivative n L τ q Z + τ Z * torusDerivative n L ψ q Z :=
    OAI.HardSphere.coordDerivative_mul (hψ.differentiable (by simp))
      (hτ.differentiable (by simp)) q
  have he := (hf.2 (fun Z => ψ Z * τ Z) (hψ.mul hτ) q).2.2
  have hleft : (∫ Z, f Z * torusDerivative n L (fun Z => ψ Z * τ Z) q Z ∂torusLaw n L) =
      (∫ Z, (f Z * ψ Z) * torusDerivative n L τ q Z ∂torusLaw n L) +
        ∫ Z, (f Z * torusDerivative n L ψ q Z) * τ Z ∂torusLaw n L := by
    rw [hd, ← integral_add hi0 hi1]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun Z => by ring)
  have hright : (∫ Z, g q Z * (ψ Z * τ Z) ∂torusLaw n L) =
      ∫ Z, (ψ Z * g q Z) * τ Z ∂torusLaw n L := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun Z => by ring)
  have hsum : (∫ Z,
      asL2 (torusLaw n L) (fun Z => ψ Z * g q Z + f Z * torusDerivative n L ψ q Z) Z * τ Z
        ∂torusLaw n L) =
      (∫ Z, (ψ Z * g q Z) * τ Z ∂torusLaw n L) +
        ∫ Z, (f Z * torusDerivative n L ψ q Z) * τ Z ∂torusLaw n L := by
    rw [← integral_add hi2 hi1]
    apply integral_congr_ae
    filter_upwards [hc] with Z hZ
    rw [hZ]
    ring
  rw [hleft, hright] at he
  rw [hsum]
  linear_combination he

theorem weakGradient_mul_smooth {n : ℕ} {L : Length}
    {f ψ : Configuration n L → ℂ} {g : Direction n → TorusL2 n L}
    (hf : HasWeakGradient n L f g)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift n => ψ (project n L Y))) :
    ∀ᵐ Z ∂torusLaw n L, ∀ q,
      weakGradient n L (fun Z => f Z * ψ Z) q Z =
        ψ Z * g q Z + f Z * torusDerivative n L ψ q Z := by
  rw [weakGradient_eq (hasWeakGradient_mul_smooth hf hψ)]
  apply Filter.eventually_all.mpr
  intro q
  apply asL2_coeFn
  have hψtop : MemLp ψ ⊤ (torusLaw n L) :=
    continuous_memLp (OAI.HardSphere.continuous_of_continuous_lift hψ.continuous) ⊤
  have hdψtop : MemLp (torusDerivative n L ψ q) ⊤ (torusLaw n L) :=
    continuous_memLp (OAI.HardSphere.continuous_coordDerivative hψ q) ⊤
  exact (hψtop.mul (Lp.memLp (g q))).add (hf.1.mul hdψtop)

end SFLean.Full.W.NIX026
