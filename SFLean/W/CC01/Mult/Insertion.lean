module

public import SFLean.W.CC01.Mult.WeakClosure

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.CC01.Mult
open SFLean.Full.Operators SFLean.Full.Normal

theorem multiplier_mem_top {n : ℕ} {L : Length}
    {Φ : Configuration n L → ℂ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ) :
    MemLp Φ ∞ (torusLaw n L) := NIX026.continuous_memLp hΦ.continuous ∞

theorem multiplier_derivative_mem_top {n : ℕ} {L : Length}
    {Φ : Configuration n L → ℂ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    (p : Direction n) : MemLp (torusDerivative n L Φ p) ∞ (torusLaw n L) := by
  apply memLp_top_of_bound (NIX039.torusDerivative_measurable n L Φ p).aestronglyMeasurable K
  apply Filter.Eventually.of_forall
  exact NIX039.torusDerivative_bound
    (by simpa only [mul_one, Function.comp_def] using hΦ.comp (NIX039.project_lipschitz n L)) p

def lipschitzInsertion {n : ℕ} {L : Length}
    (Φ : Configuration (n + 1) L → ℂ) {K : ℝ≥0} (hΦ : LipschitzWith K Φ) :
    TorusJet n L →L[ℂ] TorusJet (n + 1) L :=
  NIX024.insertionMap Φ (multiplier_mem_top hΦ)
    (torusDerivative (n + 1) L Φ) (multiplier_derivative_mem_top hΦ)

theorem insertion_scalar_ae {n : ℕ} {L : Length}
    {Φ : Configuration (n + 1) L → ℂ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    (u : TorusJet n L) :
    scalar (lipschitzInsertion Φ hΦ u) =ᵐ[torusLaw (n + 1) L]
      fun Z => scalar u (tailConfiguration Z) * Φ Z :=
  NIX024.coe_insertionScalar Φ (multiplier_mem_top hΦ) (scalar u)

theorem insertion_gradient_zero_ae {n : ℕ} {L : Length}
    {Φ : Configuration (n + 1) L → ℂ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    (u : TorusJet n L) (c : Fin 3) :
    gradient (lipschitzInsertion Φ hΦ u) (0, c) =ᵐ[torusLaw (n + 1) L]
      fun Z => scalar u (tailConfiguration Z) * torusDerivative (n + 1) L Φ (0, c) Z := by
  unfold lipschitzInsertion
  rw [NIX024.gradient_insertionMap_zero]
  exact NIX024.coe_insertionScalar _ _ _

theorem insertion_gradient_succ_ae {n : ℕ} {L : Length}
    {Φ : Configuration (n + 1) L → ℂ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    (u : TorusJet n L) (i : Fin n) (c : Fin 3) :
    gradient (lipschitzInsertion Φ hΦ u) (i.succ, c) =ᵐ[torusLaw (n + 1) L]
      fun Z => gradient u (i, c) (tailConfiguration Z) * Φ Z +
        scalar u (tailConfiguration Z) * torusDerivative (n + 1) L Φ (i.succ, c) Z := by
  unfold lipschitzInsertion
  rw [NIX024.gradient_insertionMap_succ]
  exact (Lp.coeFn_add _ _).trans
    ((NIX024.coe_insertionScalar _ _ _).add (NIX024.coe_insertionScalar _ _ _))

theorem insertion_core_weak {n : ℕ} {L : Length} {a : ℝ}
    {Φ : Configuration (n + 1) L → ℂ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    {u : TorusJet n L} (hu : u ∈ torusSmoothJets n L a) :
    HasWeakGradient (n + 1) L (fun Z => scalar (lipschitzInsertion Φ hΦ u) Z)
      (gradient (lipschitzInsertion Φ hΦ u)) := by
  rcases hu with ⟨f, hf, _hc, _ha, _hs, h0, hg, rfl⟩
  let u := makeJet (h0.toLp f) (fun q => (hg q).toLp (torusDerivative n L f q))
  have htail : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift (n + 1) => f (tailConfiguration (project (n + 1) L Y))) :=
    OAI.HardSphere.smooth_tail hf
  obtain ⟨C, hC⟩ := NIX039.smooth_lift_lipschitz
    (f := fun Z => f (tailConfiguration Z)) htail
  have hΦlift : LipschitzWith K (fun Y => Φ (project (n + 1) L Y)) := by
    simpa only [mul_one, Function.comp_def] using
      hΦ.comp (NIX039.project_lipschitz (n + 1) L)
  obtain ⟨B, hB⟩ := NIX039.mul_lift_lipschitz
    (f := fun Z => f (tailConfiguration Z)) (g := Φ) hC hΦlift
  have hw := NIX039.hasWeakGradient_classical
    (f := fun Z => f (tailConfiguration Z) * Φ Z) hB
  have hs : (fun Z => scalar u (tailConfiguration Z) * Φ Z) =ᵐ[torusLaw (n + 1) L]
      (fun Z => f (tailConfiguration Z) * Φ Z) := by
    filter_upwards [(NIX024.tail_quasiPreserving n L).ae_eq_comp h0.coeFn_toLp] with Z hZ
    exact congrArg (fun z => z * Φ Z) hZ
  have he : gradient (lipschitzInsertion Φ hΦ u) =
      (fun p => (NIX039.torusDerivative_memLp
        (f := fun Z => f (tailConfiguration Z) * Φ Z) hB p).toLp
        (torusDerivative (n + 1) L (fun Z => f (tailConfiguration Z) * Φ Z) p)) := by
    funext p
    apply Lp.ext
    have hd := NIX039.ae_lift_differentiable hΦ
    rcases p with ⟨i, c⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · filter_upwards [insertion_gradient_zero_ae hΦ u c,
        (NIX024.tail_quasiPreserving n L).ae_eq_comp h0.coeFn_toLp,
        (NIX039.torusDerivative_memLp (f := fun Z => f (tailConfiguration Z) * Φ Z)
          hB (0, c)).coeFn_toLp, hd] with Z hZ hfZ htZ hdZ
      change scalar u (tailConfiguration Z) = f (tailConfiguration Z) at hfZ
      rw [hZ, hfZ, htZ, NIX039.torusDerivative_mul
        (f := fun Z => f (tailConfiguration Z)) (g := Φ)
        (htail.differentiable (by simp) _) hdZ]
      have hz := congrFun (OAI.HardSphere.coordDerivative_tail_zero
        (hf.differentiable (by simp)) c) Z
      change torusDerivative (n + 1) L (fun Z => f (tailConfiguration Z)) (0, c) Z = 0 at hz
      rw [hz, zero_mul, zero_add]
    · filter_upwards [insertion_gradient_succ_ae hΦ u j c,
        (NIX024.tail_quasiPreserving n L).ae_eq_comp h0.coeFn_toLp,
        (NIX024.tail_quasiPreserving n L).ae_eq_comp (hg (j, c)).coeFn_toLp,
        (NIX039.torusDerivative_memLp (f := fun Z => f (tailConfiguration Z) * Φ Z)
          hB (j.succ, c)).coeFn_toLp, hd]
        with Z hZ hfZ hgZ htZ hdZ
      change scalar u (tailConfiguration Z) = f (tailConfiguration Z) at hfZ
      change gradient u (j, c) (tailConfiguration Z) =
        torusDerivative n L f (j, c) (tailConfiguration Z) at hgZ
      rw [hZ, hfZ, hgZ, htZ, NIX039.torusDerivative_mul
        (f := fun Z => f (tailConfiguration Z)) (g := Φ)
        (htail.differentiable (by simp) _) hdZ]
      have hz := congrFun (OAI.HardSphere.coordDerivative_tail_succ
        (hf.differentiable (by simp)) j c) Z
      change torusDerivative (n + 1) L (fun Z => f (tailConfiguration Z)) (j.succ, c) Z =
        torusDerivative n L f (j, c) (tailConfiguration Z) at hz
      rw [hz]
  rw [← he] at hw
  exact NIX024.hasWeakGradient_congr_ae ((insertion_scalar_ae hΦ u).trans hs).symm hw

theorem insertion_weak {n : ℕ} {L : Length} {a : ℝ}
    {Φ : Configuration (n + 1) L → ℂ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    {u : TorusJet n L} (hu : u ∈ torusFormDomain n L a) :
    HasWeakGradient (n + 1) L (fun Z => scalar u (tailConfiguration Z) * Φ Z)
      (gradient (lipschitzInsertion Φ hΦ u)) :=
  NIX024.hasWeakGradient_congr_ae (insertion_scalar_ae hΦ u)
    (weak_gradient_of_core_map (lipschitzInsertion Φ hΦ)
      (fun _ hv => insertion_core_weak hΦ hv) hu)

theorem insertion_eq_functionJet {n : ℕ} {L : Length} {a : ℝ}
    {Φ : Configuration (n + 1) L → ℂ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    {u : TorusJet n L} (hu : u ∈ torusFormDomain n L a) :
    lipschitzInsertion Φ hΦ u = functionJet (n + 1) L
      (fun Z => scalar u (tailConfiguration Z) * Φ Z) :=
  NIX024.eq_functionJet_of_weakGradient (insertion_scalar_ae hΦ u) (insertion_weak hΦ hu)

end SFLean.Full.W.CC01.Mult

namespace SFLean.Full.W.CC01

theorem H1MultiplierStatement_holds : SFLean.Full.Normal.H1MultiplierStatement := by
  intro n L Φ K hΦ
  exact ⟨Mult.lipschitzInsertion Φ hΦ, fun _ _ hu => Mult.insertion_eq_functionJet hΦ hu⟩

end SFLean.Full.W.CC01
