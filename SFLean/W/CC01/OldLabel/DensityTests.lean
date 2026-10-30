module

public import SFLean.W.CC01.OldLabel.Rows
public import SFLean.W.OPW009.Density

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.OldLabel
open SFLean.Full.Operators SFLean.Full.Normal

def oldSymmetrize {n : ℕ} {L : Length} (f : Configuration (n + 1) L → ℂ) :
    Configuration (n + 1) L → ℂ :=
  fun X => ∑ σ : Equiv.Perm (Fin n), f (oldPermute σ X)

theorem oldSymmetrize_invariant {n : ℕ} {L : Length}
    (f : Configuration (n + 1) L → ℂ) (τ : Equiv.Perm (Fin n))
    (X : Configuration (n + 1) L) : oldSymmetrize f (oldPermute τ X) = oldSymmetrize f X := by
  simp only [oldSymmetrize, NIX021.oldPermute_comp]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => f (oldPermute σ X))

theorem oldSymmetrize_smooth {n : ℕ} {L : Length}
    {f : Configuration (n + 1) L → ℂ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift (n + 1) => f (project (n + 1) L Y))) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift (n + 1) => oldSymmetrize f (project (n + 1) L Y)) := by
  unfold oldSymmetrize
  simp_rw [← fixFirst_permute]
  exact ContDiff.sum fun σ _ => hs.comp (OAI.HardSphere.permuteLift (fixFirst σ)).contDiff

theorem oldSymmetrize_support {n : ℕ} {L : Length} {a : ℝ}
    {f : Configuration (n + 1) L → ℂ} (hs : tsupport f ⊆ torusAllowed (n + 1) L a) :
    tsupport (oldSymmetrize f) ⊆ torusAllowed (n + 1) L a := by
  have he : oldSymmetrize f = ∑ σ : Equiv.Perm (Fin n), f ∘ torusPermute (fixFirst σ) := by
    ext X
    simp only [oldSymmetrize, Finset.sum_apply, Function.comp_apply, fixFirst_permute]
  rw [he]
  apply OPW009.tsupport_sum_subset
  intro σ _ X hX
  have hf : torusPermute (fixFirst σ) X ∈ tsupport f :=
    tsupport_comp_subset_preimage (f := torusPermute (fixFirst σ)) f
      (continuous_pi fun i => continuous_apply ((fixFirst σ) i)) hX
  have hp := hs hf
  intro i j hij
  simpa only [torusPermute, Equiv.apply_symm_apply] using
    hp ((fixFirst σ).symm i) ((fixFirst σ).symm j) ((fixFirst σ).symm.injective.ne hij)

theorem oldSymmetrize_toLp {n : ℕ} {L : Length}
    {f : Configuration (n + 1) L → ℂ}
    (hf : MemLp f 2 (torusLaw (n + 1) L))
    (hg : MemLp (oldSymmetrize f) 2 (torusLaw (n + 1) L)) :
    (∑ σ : Equiv.Perm (Fin n), NIX021.oldPullback σ (hf.toLp f)) =
      hg.toLp (oldSymmetrize f) := by
  apply Lp.ext
  have hp : ∀ σ : Equiv.Perm (Fin n),
      NIX021.oldPullback σ (hf.toLp f) =ᵐ[torusLaw (n + 1) L] f ∘ oldPermute σ := fun σ =>
    (NIX021.oldPullback_ae σ _).trans
      ((NIX021.oldPermute_measurePreserving σ).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun σ : Equiv.Perm (Fin n) => NIX021.oldPullback σ (hf.toLp f)),
    Filter.eventually_all.mpr hp, hg.coeFn_toLp] with X hsum hσ hgX
  rw [hsum, hgX]
  change (∑ σ, _) = ∑ σ, _
  exact Finset.sum_congr rfl fun σ _ => hσ σ

theorem oldSmoothScalar_mem_space {n : ℕ} {L : Length} {a : ℝ}
    {f : Configuration (n + 1) L → ℂ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift (n + 1) => f (project (n + 1) L Y)))
    (hsupp : tsupport f ⊆ torusAllowed (n + 1) L a)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) X, f (oldPermute σ X) = f X)
    (hf : MemLp f 2 (torusLaw (n + 1) L)) :
    hf.toLp f ∈ physicalSpace (distinguishedDomain n L a) := by
  letI := OPW009.torusLaw_finite (n + 1) L
  have hg : ∀ p, MemLp (torusDerivative (n + 1) L f p) 2 (torusLaw (n + 1) L) := fun p =>
    (OAI.HardSphere.continuous_coordDerivative hs p).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let u := makeJet (hf.toLp f) (fun p => (hg p).toLp (torusDerivative (n + 1) L f p))
  have hu : u ∈ distinguishedSmoothJets n L a :=
    ⟨f, hs, HasCompactSupport.of_compactSpace _, hsupp, hsym, hf, hg, rfl⟩
  exact (Submodule.span ℂ (scalar '' distinguishedDomain n L a)).le_topologicalClosure
    (Submodule.subset_span ⟨u, subset_closure hu, rfl⟩)

theorem oldSymmetrizedScalar_mem_space {n : ℕ} {L : Length} {a : ℝ}
    {f : Configuration (n + 1) L → ℂ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift (n + 1) => f (project (n + 1) L Y)))
    (hsupp : tsupport f ⊆ torusAllowed (n + 1) L a)
    (hf : MemLp f 2 (torusLaw (n + 1) L)) :
    (∑ σ : Equiv.Perm (Fin n), NIX021.oldPullback σ (hf.toLp f)) ∈
      physicalSpace (distinguishedDomain n L a) := by
  letI := OPW009.torusLaw_finite (n + 1) L
  have hg : MemLp (oldSymmetrize f) 2 (torusLaw (n + 1) L) :=
    (OAI.HardSphere.continuous_of_continuous_lift
      (oldSymmetrize_smooth hs).continuous).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [oldSymmetrize_toLp hf hg]
  exact oldSmoothScalar_mem_space (oldSymmetrize_smooth hs) (oldSymmetrize_support hsupp)
    (oldSymmetrize_invariant f) hg

end SFLean.Full.W.CC01.OldLabel
