module

public import SFLean.W.CC01.Mult.Insertion
public import SFLean.W.NIX024.SmoothMultiplier

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.ARM1801

open SFLean.Full.Operators SFLean.Full.Normal

theorem liftMultiplier_mem_top {n : ℕ} {L : Length}
    {Φ : Configuration (n+1) L → ℂ} {K : ℝ≥0}
    (hΦ : LipschitzWith K (fun Y => Φ (project (n+1) L Y))) :
    MemLp Φ ∞ (torusLaw (n+1) L) :=
  SFLean.Full.W.NIX026.continuous_memLp
    (OAI.HardSphere.continuous_of_continuous_lift hΦ.continuous) ∞

theorem liftMultiplier_derivative_mem_top {n : ℕ} {L : Length}
    {Φ : Configuration (n+1) L → ℂ} {K : ℝ≥0}
    (hΦ : LipschitzWith K (fun Y => Φ (project (n+1) L Y))) (p : Direction (n+1)) :
    MemLp (torusDerivative (n+1) L Φ p) ∞ (torusLaw (n+1) L) := by
  apply memLp_top_of_bound
    (SFLean.Full.W.NIX039.torusDerivative_measurable (n+1) L Φ p).aestronglyMeasurable K
  exact Filter.Eventually.of_forall (SFLean.Full.W.NIX039.torusDerivative_bound hΦ p)

def liftInsertion {n : ℕ} {L : Length} (Φ : Configuration (n+1) L → ℂ) {K : ℝ≥0}
    (hΦ : LipschitzWith K (fun Y => Φ (project (n+1) L Y))) :
    TorusJet n L →L[ℂ] TorusJet (n+1) L :=
  SFLean.Full.W.NIX024.insertionMap Φ (liftMultiplier_mem_top hΦ)
    (torusDerivative (n+1) L Φ) (liftMultiplier_derivative_mem_top hΦ)

theorem liftInsertion_scalar_ae {n : ℕ} {L : Length}
    {Φ : Configuration (n+1) L → ℂ} {K : ℝ≥0}
    (hΦ : LipschitzWith K (fun Y => Φ (project (n+1) L Y))) (u : TorusJet n L) :
    scalar (liftInsertion Φ hΦ u) =ᵐ[torusLaw (n+1) L]
      fun Z => scalar u (tailConfiguration Z) * Φ Z :=
  SFLean.Full.W.NIX024.coe_insertionScalar Φ (liftMultiplier_mem_top hΦ) (scalar u)

theorem liftInsertion_zero_ae {n : ℕ} {L : Length}
    {Φ : Configuration (n+1) L → ℂ} {K : ℝ≥0}
    (hΦ : LipschitzWith K (fun Y => Φ (project (n+1) L Y))) (u : TorusJet n L) (c : Fin 3) :
    gradient (liftInsertion Φ hΦ u) (0,c) =ᵐ[torusLaw (n+1) L]
      fun Z => scalar u (tailConfiguration Z) * torusDerivative (n+1) L Φ (0,c) Z := by
  unfold liftInsertion
  rw [SFLean.Full.W.NIX024.gradient_insertionMap_zero]
  exact SFLean.Full.W.NIX024.coe_insertionScalar _ _ _

theorem liftInsertion_succ_ae {n : ℕ} {L : Length}
    {Φ : Configuration (n+1) L → ℂ} {K : ℝ≥0}
    (hΦ : LipschitzWith K (fun Y => Φ (project (n+1) L Y))) (u : TorusJet n L)
    (i : Fin n) (c : Fin 3) :
    gradient (liftInsertion Φ hΦ u) (i.succ,c) =ᵐ[torusLaw (n+1) L]
      fun Z => gradient u (i,c) (tailConfiguration Z) * Φ Z +
        scalar u (tailConfiguration Z) * torusDerivative (n+1) L Φ (i.succ,c) Z := by
  unfold liftInsertion
  rw [SFLean.Full.W.NIX024.gradient_insertionMap_succ]
  exact (Lp.coeFn_add _ _).trans
    ((SFLean.Full.W.NIX024.coe_insertionScalar _ _ _).add
      (SFLean.Full.W.NIX024.coe_insertionScalar _ _ _))

theorem liftInsertion_smooth_weak {n : ℕ} {L : Length}
    {Φ : Configuration (n+1) L → ℂ} {K : ℝ≥0}
    (hΦ : LipschitzWith K (fun Y => Φ (project (n+1) L Y)))
    (f : Configuration n L → ℂ)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => f (project n L Y)))
    (h0 : MemLp f 2 (torusLaw n L))
    (hg : ∀ p, MemLp (torusDerivative n L f p) 2 (torusLaw n L)) :
    let u := makeJet (h0.toLp f) (fun p => (hg p).toLp (torusDerivative n L f p))
    HasWeakGradient (n+1) L (fun Z => scalar (liftInsertion Φ hΦ u) Z)
      (gradient (liftInsertion Φ hΦ u)) := by
  let u := makeJet (h0.toLp f) (fun p => (hg p).toLp (torusDerivative n L f p))
  have htail : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift (n+1) => f (tailConfiguration (project (n+1) L Y))) :=
    OAI.HardSphere.smooth_tail hf
  obtain ⟨C, hC⟩ := SFLean.Full.W.NIX039.smooth_lift_lipschitz
    (f := fun Z => f (tailConfiguration Z)) htail
  obtain ⟨B, hB⟩ := SFLean.Full.W.NIX039.mul_lift_lipschitz
    (f := fun Z => f (tailConfiguration Z)) (g := Φ) hC hΦ
  have hw := SFLean.Full.W.NIX039.hasWeakGradient_classical
    (f := fun Z => f (tailConfiguration Z) * Φ Z) hB
  have hs : (fun Z => scalar u (tailConfiguration Z) * Φ Z) =ᵐ[torusLaw (n+1) L]
      (fun Z => f (tailConfiguration Z) * Φ Z) := by
    filter_upwards [(SFLean.Full.W.NIX024.tail_quasiPreserving n L).ae_eq_comp
      h0.coeFn_toLp] with Z hZ
    exact congrArg (fun z => z * Φ Z) hZ
  have he : gradient (liftInsertion Φ hΦ u) =
      (fun p => (SFLean.Full.W.NIX039.torusDerivative_memLp
        (f := fun Z => f (tailConfiguration Z) * Φ Z) hB p).toLp
        (torusDerivative (n+1) L (fun Z => f (tailConfiguration Z) * Φ Z) p)) := by
    funext p
    apply Lp.ext
    have hd := SFLean.Full.W.NIX039.ae_lift_differentiable_of_lift hΦ
    rcases p with ⟨i,c⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · filter_upwards [liftInsertion_zero_ae hΦ u c,
        (SFLean.Full.W.NIX024.tail_quasiPreserving n L).ae_eq_comp h0.coeFn_toLp,
        (SFLean.Full.W.NIX039.torusDerivative_memLp
          (f := fun Z => f (tailConfiguration Z) * Φ Z) hB (0,c)).coeFn_toLp, hd]
        with Z hZ hfZ htZ hdZ
      change scalar u (tailConfiguration Z) = f (tailConfiguration Z) at hfZ
      rw [hZ, hfZ, htZ, SFLean.Full.W.NIX039.torusDerivative_mul
        (f := fun Z => f (tailConfiguration Z)) (g := Φ)
        (htail.differentiable (by simp) _) hdZ]
      have hz := congrFun (OAI.HardSphere.coordDerivative_tail_zero
        (hf.differentiable (by simp)) c) Z
      change torusDerivative (n+1) L (fun Z => f (tailConfiguration Z)) (0,c) Z = 0 at hz
      rw [hz, zero_mul, zero_add]
    · filter_upwards [liftInsertion_succ_ae hΦ u k c,
        (SFLean.Full.W.NIX024.tail_quasiPreserving n L).ae_eq_comp h0.coeFn_toLp,
        (SFLean.Full.W.NIX024.tail_quasiPreserving n L).ae_eq_comp (hg (k,c)).coeFn_toLp,
        (SFLean.Full.W.NIX039.torusDerivative_memLp
          (f := fun Z => f (tailConfiguration Z) * Φ Z) hB (k.succ,c)).coeFn_toLp, hd]
        with Z hZ hfZ hgZ htZ hdZ
      change scalar u (tailConfiguration Z) = f (tailConfiguration Z) at hfZ
      change gradient u (k,c) (tailConfiguration Z) = torusDerivative n L f (k,c)
        (tailConfiguration Z) at hgZ
      rw [hZ, hfZ, hgZ, htZ, SFLean.Full.W.NIX039.torusDerivative_mul
        (f := fun Z => f (tailConfiguration Z)) (g := Φ)
        (htail.differentiable (by simp) _) hdZ]
      have hz := congrFun (OAI.HardSphere.coordDerivative_tail_succ
        (hf.differentiable (by simp)) k c) Z
      change torusDerivative (n+1) L (fun Z => f (tailConfiguration Z)) (k.succ,c) Z =
        torusDerivative n L f (k,c) (tailConfiguration Z) at hz
      rw [hz]
  rw [← he] at hw
  exact SFLean.Full.W.NIX024.hasWeakGradient_congr_ae
    ((liftInsertion_scalar_ae hΦ u).trans hs).symm hw

theorem weak_gradient_of_donor_map {n m : ℕ} {L : Length} {a : ℝ}
    (A : OAI.HardSphere.Jet n L →L[ℂ] TorusJet m L)
    (hA : ∀ t : OAI.HardSphere.SmoothTest n L a,
      HasWeakGradient m L (fun Z => scalar (A t.jet) Z) (gradient (A t.jet)))
    {u : OAI.HardSphere.Jet n L} (hu : u ∈ OAI.HardSphere.dirichletDomain n L a) :
    HasWeakGradient m L (fun Z => scalar (A u) Z) (gradient (A u)) := by
  refine ⟨Lp.memLp _, ?_⟩
  intro τ hτ p
  have ht := SFLean.Full.W.NIX026.continuous_memLp
    (OAI.HardSphere.continuous_of_continuous_lift hτ.continuous) 2
  have hd : MemLp (torusDerivative m L τ p) 2 (torusLaw m L) :=
    SFLean.Full.W.NIX026.continuous_memLp
    (OAI.HardSphere.continuous_coordDerivative hτ p) 2
  refine ⟨(Lp.memLp _).integrable_mul hd, (Lp.memLp _).integrable_mul ht, ?_⟩
  let t := asL2 (torusLaw m L) (fun Z => star (τ Z))
  let d := asL2 (torusLaw m L) (fun Z => star (torusDerivative m L τ p Z))
  have hc : IsClosed {v : OAI.HardSphere.Jet n L |
      inner ℂ d (scalar (A v)) + inner ℂ t (gradient (A v) p) = 0} :=
    isClosed_eq
      ((continuous_const.inner ((PiLp.continuous_apply 2 _ none).comp A.continuous)).add
        (continuous_const.inner ((PiLp.continuous_apply 2 _ (some p)).comp A.continuous)))
      continuous_const
  have hs : Set.range (OAI.HardSphere.SmoothTest.jet (N := n) (L := L) (a := a)) ⊆
      {v | inner ℂ d (scalar (A v)) + inner ℂ t (gradient (A v) p) = 0} := by
    rintro _ ⟨v, rfl⟩
    change inner ℂ d (scalar (A v.jet)) + inner ℂ t (gradient (A v.jet) p) = 0
    dsimp only [d, t]
    rw [SFLean.Full.W.CC01.Mult.inner_test hd, SFLean.Full.W.CC01.Mult.inner_test ht,
      ((hA v).2 τ hτ p).2.2, neg_add_cancel]
  have he := closure_minimal hs hc hu
  change inner ℂ d (scalar (A u)) + inner ℂ t (gradient (A u) p) = 0 at he
  dsimp only [d, t] at he
  rw [SFLean.Full.W.CC01.Mult.inner_test hd, SFLean.Full.W.CC01.Mult.inner_test ht] at he
  exact eq_neg_iff_add_eq_zero.mpr he

theorem namedJetMap_smooth (n : ℕ) (L : Length) (a : ℝ)
    (t : OAI.HardSphere.SmoothTest n L a) :
    ∃ (h0 : MemLp t.toFun 2 (torusLaw n L))
      (hg : ∀ p, MemLp (torusDerivative n L t.toFun p) 2 (torusLaw n L)),
      SFLean.Full.W.NIX024.namedJetMap n L t.jet =
        makeJet (h0.toLp t.toFun) (fun p => (hg p).toLp (torusDerivative n L t.toFun p)) := by
  have h0 : MemLp t.toFun 2 (torusLaw n L) := by
    rw [SFLean.Full.W.NIX024.torusLaw_eq]
    convert! t.memLp using 1
  have hg (p : Direction n) : MemLp (torusDerivative n L t.toFun p) 2 (torusLaw n L) := by
    rw [SFLean.Full.W.NIX024.torusLaw_eq]
    convert! t.partial_memLp p using 1
  refine ⟨h0, hg, ?_⟩
  apply PiLp.ext
  intro p
  cases p with
  | none =>
    change (SFLean.Full.W.NIX024.scalarLawEquiv n L).symm (t.memLp.toLp t.toFun) =
      h0.toLp t.toFun
    apply (SFLean.Full.W.NIX024.scalarLawEquiv n L).symm_apply_eq.mpr
    exact (SFLean.Full.W.NIX024.changeLawEquiv_toLp
      (SFLean.Full.W.NIX024.torusLaw_eq n L) h0 t.memLp).symm
  | some p =>
    change (SFLean.Full.W.NIX024.scalarLawEquiv n L).symm ((t.partial_memLp p).toLp _) =
      (hg p).toLp _
    apply (SFLean.Full.W.NIX024.scalarLawEquiv n L).symm_apply_eq.mpr
    exact (SFLean.Full.W.NIX024.changeLawEquiv_toLp
      (SFLean.Full.W.NIX024.torusLaw_eq n L) (hg p) (t.partial_memLp p)).symm

theorem liftInsertion_weak_of_donor {n : ℕ} {L : Length} {a : ℝ}
    {Φ : Configuration (n+1) L → ℂ} {K : ℝ≥0}
    (hΦ : LipschitzWith K (fun Y => Φ (project (n+1) L Y)))
    {u : OAI.HardSphere.Jet n L} (hu : u ∈ OAI.HardSphere.dirichletDomain n L a) :
    HasWeakGradient (n+1) L
      (fun Z => scalar (SFLean.Full.W.NIX024.namedJetMap n L u) (tailConfiguration Z) * Φ Z)
      (gradient (liftInsertion Φ hΦ (SFLean.Full.W.NIX024.namedJetMap n L u))) := by
  apply SFLean.Full.W.NIX024.hasWeakGradient_congr_ae (liftInsertion_scalar_ae hΦ _)
  apply weak_gradient_of_donor_map
    ((liftInsertion Φ hΦ).comp (SFLean.Full.W.NIX024.namedJetMap n L)) ?_ hu
  intro t
  dsimp only [ContinuousLinearMap.comp_apply]
  obtain ⟨h0, hg, he⟩ := namedJetMap_smooth n L a t
  rw [he]
  exact liftInsertion_smooth_weak hΦ t.toFun t.smooth h0 hg

end SFLean.Full.W.ARM1801
