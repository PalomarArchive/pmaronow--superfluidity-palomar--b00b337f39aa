module

public import SFLean.Full.Normal.TraceComparison
public import SFLean.W.OPW009.Measure

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX021
open SFLean.Full.Operators SFLean.Full.Normal

theorem oldPermute_one {n : ℕ} {L : Length} (Z : Configuration (n + 1) L) :
    oldPermute (1 : Equiv.Perm (Fin n)) Z = Z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [oldPermute]

theorem oldPermute_comp {n : ℕ} {L : Length} (σ τ : Equiv.Perm (Fin n))
    (Z : Configuration (n + 1) L) :
    oldPermute σ (oldPermute τ Z) = oldPermute (τ * σ) Z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [oldPermute, Equiv.Perm.mul_apply]

theorem oldPermute_measurePreserving {n : ℕ} {L : Length}
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (oldPermute (L := L) σ) (torusLaw (n + 1) L)
      (torusLaw (n + 1) L) := by
  convert OPW009.torusPermute_measurePreserving (L := L) (fixFirst σ) using 1
  exact (funext (fixFirst_permute σ)).symm

def oldPullback {n : ℕ} {L : Length} (σ : Equiv.Perm (Fin n)) :
    TorusL2 (n + 1) L →L[ℂ] TorusL2 (n + 1) L :=
  OPW009.torusPullback (fixFirst σ)

theorem oldPullback_ae {n : ℕ} {L : Length} (σ : Equiv.Perm (Fin n))
    (f : TorusL2 (n + 1) L) :
    oldPullback σ f =ᵐ[torusLaw (n + 1) L] fun X => f (oldPermute σ X) := by
  simpa only [oldPullback, fixFirst_permute] using
    OPW009.torusPullback_ae (fixFirst σ) f

theorem oldPullback_one {n : ℕ} {L : Length} (f : TorusL2 (n + 1) L) :
    oldPullback (1 : Equiv.Perm (Fin n)) f = f := by
  apply Lp.ext
  simpa only [oldPermute_one] using oldPullback_ae (1 : Equiv.Perm (Fin n)) f

theorem oldPullback_mul {n : ℕ} {L : Length} (σ τ : Equiv.Perm (Fin n))
    (f : TorusL2 (n + 1) L) :
    oldPullback σ (oldPullback τ f) = oldPullback (σ * τ) f := by
  apply Lp.ext
  filter_upwards [oldPullback_ae σ (oldPullback τ f),
    (oldPermute_measurePreserving σ).quasiMeasurePreserving.ae_eq_comp
      (oldPullback_ae τ f), oldPullback_ae (σ * τ) f] with X hσ hτ hστ
  exact hσ.trans (hτ.trans (by
    simpa only [Function.comp_apply, oldPermute_comp] using hστ.symm))

theorem oldPullback_inner {n : ℕ} {L : Length} (σ : Equiv.Perm (Fin n))
    (f g : TorusL2 (n + 1) L) :
    inner ℂ (oldPullback σ f) (oldPullback σ g) = inner ℂ f g :=
  (Lp.compMeasurePreservingₗᵢ ℂ _
    (OPW009.torusPermute_measurePreserving (L := L) (fixFirst σ))).inner_map_map f g

def oldProjection (n : ℕ) (L : Length) :
    TorusL2 (n + 1) L →L[ℂ] TorusL2 (n + 1) L :=
  (n.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), oldPullback (L := L) σ

theorem oldProjection_apply (n : ℕ) (L : Length) (f : TorusL2 (n + 1) L) :
    oldProjection n L f =
      (n.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), oldPullback σ f := by
  simp only [oldProjection, smul_apply, sum_apply]

theorem oldProjection_invariant {n : ℕ} {L : Length} (τ : Equiv.Perm (Fin n))
    (f : TorusL2 (n + 1) L) :
    oldPullback τ (oldProjection n L f) = oldProjection n L f := by
  simp only [oldProjection_apply, map_smul, map_sum, oldPullback_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => oldPullback σ f)

theorem oldProjection_eq_self {n : ℕ} {L : Length} (f : TorusL2 (n + 1) L)
    (hf : ∀ σ : Equiv.Perm (Fin n), oldPullback σ f = f) :
    oldProjection n L f = f := by
  rw [oldProjection_apply]
  simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

theorem oldProjection_idempotent (n : ℕ) (L : Length) (f : TorusL2 (n + 1) L) :
    oldProjection n L (oldProjection n L f) = oldProjection n L f :=
  oldProjection_eq_self _ (fun σ => oldProjection_invariant σ f)

theorem oldProjection_eq_self_iff {n : ℕ} {L : Length} (f : TorusL2 (n + 1) L) :
    oldProjection n L f = f ↔
      ∀ σ : Equiv.Perm (Fin n), oldPullback σ f = f := by
  constructor
  · intro hf σ
    rw [← hf]
    exact oldProjection_invariant σ f
  · exact oldProjection_eq_self f

theorem oldProjection_fixed_ae {n : ℕ} {L : Length} (f : TorusL2 (n + 1) L) :
    oldProjection n L f = f ↔
      ∀ σ : Equiv.Perm (Fin n),
        (fun X => f (oldPermute σ X)) =ᵐ[torusLaw (n + 1) L] f := by
  rw [oldProjection_eq_self_iff]
  constructor
  · intro hf σ
    have h := oldPullback_ae σ f
    rw [hf σ] at h
    exact h.symm
  · intro hf σ
    exact Lp.ext ((oldPullback_ae σ f).trans (hf σ))

theorem oldPullback_inner_left {n : ℕ} {L : Length} (σ : Equiv.Perm (Fin n))
    (f g : TorusL2 (n + 1) L) :
    inner ℂ (oldPullback σ f) g = inner ℂ f (oldPullback σ⁻¹ g) := by
  have h := oldPullback_inner σ f (oldPullback σ⁻¹ g)
  rwa [oldPullback_mul, mul_inv_cancel, oldPullback_one] at h

theorem oldProjection_inner (n : ℕ) (L : Length) (f g : TorusL2 (n + 1) L) :
    inner ℂ (oldProjection n L f) g = inner ℂ f (oldProjection n L g) := by
  rw [oldProjection_apply, oldProjection_apply, inner_smul_left, inner_smul_right,
    inner_sum, sum_inner]
  simp only [map_inv₀, map_natCast, oldPullback_inner_left]
  congr 1
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) (fun σ => inner ℂ f (oldPullback σ g))

theorem distinguishedSmoothJets_oldPullback {n : ℕ} {L : Length} {a : ℝ}
    {u : TorusJet (n + 1) L} (hu : u ∈ distinguishedSmoothJets n L a)
    (σ : Equiv.Perm (Fin n)) : oldPullback σ (scalar u) = scalar u := by
  rcases hu with ⟨f, _, _, _, hsym, hf, hg, rfl⟩
  change oldPullback σ (hf.toLp f) = hf.toLp f
  apply Lp.ext
  filter_upwards [oldPullback_ae σ (hf.toLp f),
    (oldPermute_measurePreserving σ).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp,
    hf.coeFn_toLp] with X hσ hc hfX
  exact hσ.trans (hc.trans ((hsym σ X).trans hfX.symm))

theorem distinguishedDomain_oldPullback {n : ℕ} {L : Length} {a : ℝ}
    {u : TorusJet (n + 1) L} (hu : u ∈ distinguishedDomain n L a)
    (σ : Equiv.Perm (Fin n)) : oldPullback σ (scalar u) = scalar u := by
  have hs : Continuous (scalar (H := TorusL2 (n + 1) L) (ι := Direction (n + 1))) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction (n + 1)) =>
      TorusL2 (n + 1) L) none).continuous
  have hclosed : IsClosed {v : TorusJet (n + 1) L | oldPullback σ (scalar v) = scalar v} :=
    isClosed_eq ((oldPullback σ).continuous.comp hs) hs
  exact (closure_minimal (fun _ hv => distinguishedSmoothJets_oldPullback hv σ) hclosed) hu

theorem physicalSpace_oldPullback {n : ℕ} {L : Length} {a : ℝ}
    {f : TorusL2 (n + 1) L} (hf : f ∈ physicalSpace (distinguishedDomain n L a))
    (σ : Equiv.Perm (Fin n)) : oldPullback σ f = f := by
  let A := oldPullback (L := L) σ - ContinuousLinearMap.id ℂ (TorusL2 (n + 1) L)
  have hs : Submodule.span ℂ (scalar '' distinguishedDomain n L a) ≤ A.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    change oldPullback σ (scalar u) - scalar u = 0
    exact sub_eq_zero.mpr (distinguishedDomain_oldPullback hu σ)
  have hk := (Submodule.topologicalClosure_minimal _ hs A.isClosed_ker) hf
  change oldPullback σ f - f = 0 at hk
  exact sub_eq_zero.mp hk

theorem physicalSpace_oldProjection {n : ℕ} {L : Length} {a : ℝ}
    {f : TorusL2 (n + 1) L} (hf : f ∈ physicalSpace (distinguishedDomain n L a)) :
    oldProjection n L f = f :=
  oldProjection_eq_self f (fun σ => physicalSpace_oldPullback hf σ)

theorem torusSmoothJets_subset_distinguished (n : ℕ) (L : Length) (a : ℝ) :
    torusSmoothJets (n + 1) L a ⊆ distinguishedSmoothJets n L a := by
  rintro u ⟨f, hs, hc, ht, hsym, hf, hg, hu⟩
  refine ⟨f, hs, hc, ht, ?_, hf, hg, hu⟩
  intro σ Z
  simpa only [fixFirst_permute] using hsym (fixFirst σ) Z

theorem torusFormDomain_subset_distinguished (n : ℕ) (L : Length) (a : ℝ) :
    torusFormDomain (n + 1) L a ⊆ distinguishedDomain n L a :=
  closure_mono (torusSmoothJets_subset_distinguished n L a)

theorem distinguishedSmoothJets_zero (L : Length) (a : ℝ) :
    distinguishedSmoothJets 0 L a = torusSmoothJets 1 L a := by
  apply Subset.antisymm
  · rintro u ⟨f, hs, hc, ht, _, hf, hg, hu⟩
    refine ⟨f, hs, hc, ht, ?_, hf, hg, hu⟩
    intro σ Z
    have hσ : σ = Equiv.refl (Fin 1) := Subsingleton.elim _ _
    subst σ
    rfl
  · exact torusSmoothJets_subset_distinguished 0 L a

theorem distinguishedDomain_zero (L : Length) (a : ℝ) :
    distinguishedDomain 0 L a = torusFormDomain 1 L a := by
  unfold distinguishedDomain torusFormDomain
  rw [distinguishedSmoothJets_zero]

theorem distinguishedHeat_zero (L : Length) (a β : ℝ) :
    distinguishedHeat 0 L a β = canonicalHeat 1 L a β := by
  simp only [distinguishedHeat, distinguishedDomain_zero, canonicalHeat, Nat.one_ne_zero,
    ite_false]

end SFLean.Full.W.NIX021
