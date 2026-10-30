module

public import SFLean.W.OPW009.Measure

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.OPW009
open SFLean.Full.Operators

theorem torusLaw_finite (N : ℕ) (L : Length) : IsFiniteMeasure (torusLaw N L) := by
  rw [torusLaw_eq]
  infer_instance

theorem scalar_continuous {N : ℕ} {L : Length} :
    Continuous (scalar : TorusJet N L → TorusL2 N L) :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => TorusL2 N L) none).continuous

theorem smooth_scalar_physical {N : ℕ} {L : Length} {a : ℝ} {u : TorusJet N L}
    (hu : u ∈ torusSmoothJets N L a) : scalar u ∈ torusPhysical N L a := by
  rcases hu with ⟨f, _, _, hs, hsym, hf, hg, rfl⟩
  change hf.toLp f ∈ torusPhysical N L a
  constructor
  · filter_upwards [hf.coeFn_toLp] with X hX
    intro hout
    rw [hX]
    exact image_eq_zero_of_notMem_tsupport (fun hmem => hout (hs hmem))
  · intro σ
    filter_upwards [hf.coeFn_toLp,
      (torusPermute_measurePreserving σ).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp]
      with X hX hp
    exact hp.trans ((hsym σ X).trans hX.symm)

theorem torusSpace_subset_physical {N : ℕ} {L : Length} {a : ℝ}
    (h : IsOpen (torusAllowed N L a)) :
    (torusSpace N L a : Set (TorusL2 N L)) ⊆ torusPhysical N L a := by
  have hd : torusFormDomain N L a ⊆
      (scalar : TorusJet N L → TorusL2 N L) ⁻¹' torusPhysical N L a :=
    closure_minimal (fun _ hu => smooth_scalar_physical hu)
      ((isClosed_torusPhysical h).preimage scalar_continuous)
  have hspan : Submodule.span ℂ (scalar '' torusFormDomain N L a) ≤
      torusPhysicalModule N L a h := by
    apply Submodule.span_le.mpr
    rintro f ⟨u, hu, rfl⟩
    exact (mem_torusPhysicalModule h _).mpr (hd hu)
  have ht := (Submodule.span ℂ (scalar '' torusFormDomain N L a)).topologicalClosure_minimal
    hspan (by
      have he : (torusPhysicalModule N L a h : Set _) = torusPhysical N L a := by
        ext f
        exact mem_torusPhysicalModule h f
      rw [he]
      exact isClosed_torusPhysical h)
  exact fun f hf => (mem_torusPhysicalModule h f).mp (ht hf)

theorem smoothScalar_mem_space {N : ℕ} {L : Length} {a : ℝ}
    {f : Configuration N L → ℂ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Lift N => f (project N L Y)))
    (hsupp : tsupport f ⊆ torusAllowed N L a)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) X, f (torusPermute σ X) = f X)
    (hf : MemLp f 2 (torusLaw N L)) : hf.toLp f ∈ torusSpace N L a := by
  letI := torusLaw_finite N L
  have hg : ∀ p, MemLp (torusDerivative N L f p) 2 (torusLaw N L) := fun p =>
    (OAI.HardSphere.continuous_coordDerivative hs p).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let u := makeJet (hf.toLp f) (fun p => (hg p).toLp (torusDerivative N L f p))
  have hu : u ∈ torusSmoothJets N L a :=
    ⟨f, hs, HasCompactSupport.of_compactSpace _, hsupp, hsym, hf, hg, rfl⟩
  exact (Submodule.span ℂ (scalar '' torusFormDomain N L a)).le_topologicalClosure
    (Submodule.subset_span ⟨u, subset_closure hu, rfl⟩)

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

def symmetrize {N : ℕ} {L : Length} (f : Configuration N L → ℂ) :
    Configuration N L → ℂ := fun X => ∑ σ : Equiv.Perm (Fin N), f (torusPermute σ X)

theorem symmetrize_invariant {N : ℕ} {L : Length} (f : Configuration N L → ℂ)
    (τ : Equiv.Perm (Fin N)) (X : Configuration N L) :
    symmetrize f (torusPermute τ X) = symmetrize f X := by
  change (∑ σ : Equiv.Perm (Fin N), f (torusPermute (τ * σ) X)) = _
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => f (torusPermute σ X))

theorem symmetrize_smooth {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Lift N => f (project N L Y))) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => symmetrize f (project N L Y)) := by
  exact ContDiff.sum fun σ _ => hs.comp (OAI.HardSphere.permuteLift σ).contDiff

theorem symmetrize_support {N : ℕ} {L : Length} {a : ℝ}
    {f : Configuration N L → ℂ} (hs : tsupport f ⊆ torusAllowed N L a) :
    tsupport (symmetrize f) ⊆ torusAllowed N L a := by
  have he : symmetrize f = ∑ σ : Equiv.Perm (Fin N), f ∘ torusPermute σ := by
    ext X
    simp [symmetrize]
  rw [he]
  apply tsupport_sum_subset
  intro σ _ X hX
  have hf : torusPermute σ X ∈ tsupport f :=
    tsupport_comp_subset_preimage (f := torusPermute σ) f
      (continuous_pi fun i => continuous_apply (σ i)) hX
  have hperm := hs hf
  intro i j hij
  simpa only [torusPermute, Equiv.apply_symm_apply] using
    hperm (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)

theorem symmetrize_toLp {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hf : MemLp f 2 (torusLaw N L)) (hg : MemLp (symmetrize f) 2 (torusLaw N L)) :
    (∑ σ : Equiv.Perm (Fin N), torusPullback σ (hf.toLp f)) = hg.toLp (symmetrize f) := by
  apply Lp.ext
  have hp : ∀ σ : Equiv.Perm (Fin N),
      torusPullback σ (hf.toLp f) =ᵐ[torusLaw N L] f ∘ torusPermute σ := fun σ =>
    (torusPullback_ae σ _).trans
      ((torusPermute_measurePreserving σ).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun σ => torusPullback σ (hf.toLp f)),
    Filter.eventually_all.mpr hp, hg.coeFn_toLp] with X hsum hσ hgX
  rw [hsum, hgX]
  change (∑ σ, _) = ∑ σ, _
  exact Finset.sum_congr rfl fun σ _ => hσ σ

theorem symmetrizedScalar_mem_space {N : ℕ} {L : Length} {a : ℝ}
    {f : Configuration N L → ℂ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Lift N => f (project N L Y)))
    (hsupp : tsupport f ⊆ torusAllowed N L a) (hf : MemLp f 2 (torusLaw N L)) :
    (∑ σ : Equiv.Perm (Fin N), torusPullback σ (hf.toLp f)) ∈ torusSpace N L a := by
  letI := torusLaw_finite N L
  have hg : MemLp (symmetrize f) 2 (torusLaw N L) :=
    (OAI.HardSphere.continuous_of_continuous_lift
      (symmetrize_smooth hs).continuous).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [symmetrize_toLp hf hg]
  exact smoothScalar_mem_space (symmetrize_smooth hs) (symmetrize_support hsupp)
    (symmetrize_invariant f) hg

end SFLean.Full.W.OPW009
