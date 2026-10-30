module

public import SFLean.W.MGX119.Carrier

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX119
open SFLean.Full.Magnetic SFLean.Full.Operators

theorem tsupport_sum_subset {X I : Type*} [TopologicalSpace X]
    (s : Finset I) (f : I → X → ℂ) (U : Set X)
    (h : ∀ i ∈ s, tsupport (f i) ⊆ U) : tsupport (∑ i ∈ s, f i) ⊆ U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (tsupport_add _ _).trans (union_subset (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

def symmetrize (p : Problem) (f : State p → ℂ) : State p → ℂ :=
  fun X => ∑ σ : Equiv.Perm (Fin p.N), f (torusPermute σ X)

theorem symmetrize_invariant (p : Problem) (f : State p → ℂ)
    (τ : Equiv.Perm (Fin p.N)) (X : State p) :
    symmetrize p f (torusPermute τ X) = symmetrize p f X := by
  change (∑ σ : Equiv.Perm (Fin p.N), f (torusPermute (τ * σ) X)) = _
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => f (torusPermute σ X))

theorem symmetrize_smooth (p : Problem) {f : State p → ℂ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => f (project p.N p.M Y))) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => symmetrize p f (project p.N p.M Y)) := by
  exact ContDiff.sum fun σ _ => hs.comp (OAI.HardSphere.permuteLift σ).contDiff

theorem symmetrize_support (p : Problem) (hpi : PermutationInvariant p)
    {f : State p → ℂ} (hs : tsupport f ⊆ p.domain) :
    tsupport (symmetrize p f) ⊆ p.domain := by
  have he : symmetrize p f = ∑ σ : Equiv.Perm (Fin p.N), f ∘ torusPermute σ := by
    ext X
    simp [symmetrize]
  rw [he]
  apply tsupport_sum_subset
  intro σ _ X hX
  have hf : torusPermute σ X ∈ tsupport f :=
    tsupport_comp_subset_preimage (f := torusPermute σ) f
      (continuous_pi fun i => continuous_apply (σ i)) hX
  exact (hpi.1 σ X).mpr (hs hf)

theorem symmetrize_toLp (p : Problem) {f : State p → ℂ}
    (hf : MemLp f 2 (torusLaw p.N p.M))
    (hg : MemLp (symmetrize p f) 2 (torusLaw p.N p.M)) :
    (∑ σ : Equiv.Perm (Fin p.N), pullback p σ (hf.toLp f)) =
      hg.toLp (symmetrize p f) := by
  apply Lp.ext
  have hp : ∀ σ : Equiv.Perm (Fin p.N),
      pullback p σ (hf.toLp f) =ᵐ[torusLaw p.N p.M] f ∘ torusPermute σ := fun σ =>
    (pullback_ae p σ _).trans
      ((permute_preserving p σ).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun σ => pullback p σ (hf.toLp f)),
    Filter.eventually_all.mpr hp, hg.coeFn_toLp] with X hsum hσ hgX
  rw [hsum, hgX]
  change (∑ σ, _) = ∑ σ, _
  exact Finset.sum_congr rfl fun σ _ => hσ σ

theorem symmetrizedScalar_mem_physicalSpace (p : Problem) (hpi : PermutationInvariant p)
    {f : State p → ℂ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => f (project p.N p.M Y)))
    (hsupp : tsupport f ⊆ p.domain) (hf : MemLp f 2 (torusLaw p.N p.M)) :
    (∑ σ : Equiv.Perm (Fin p.N), pullback p σ (hf.toLp f)) ∈
      physicalSpace (symFormDomain p) := by
  letI := torusLaw_finite p
  have hg : MemLp (symmetrize p f) 2 (torusLaw p.N p.M) :=
    (OAI.HardSphere.continuous_of_continuous_lift
      (symmetrize_smooth p hs).continuous).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [symmetrize_toLp p hf hg]
  exact smoothScalar_mem_physicalSpace p (symmetrize_smooth p hs)
    (symmetrize_support p hpi hsupp) (symmetrize_invariant p f) hg

end SFLean.Full.W.MGX119
