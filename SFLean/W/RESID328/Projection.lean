module

public import SFLean.W.RESID222.Convolution
public import SFLean.W.ACAL28.Averaging

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID328
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID222
open SFLean.Full.W.RESID222

def oldJetProjection (g : Geometry) (n : ℕ) : Jet g (n+1) →L[ℂ] Jet g (n+1) :=
  (n.factorial : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin n),
    ACAL28.permutationJet g (ARM.fixZero n π)

theorem oldJetProjection_fst (g : Geometry) (n : ℕ) (u : Jet g (n+1)) :
    (oldJetProjection g n u).1 = oldProjection g n u.1 := by
  simp only [oldJetProjection, smul_apply, sum_apply, Prod.smul_fst, Prod.fst_sum,
    oldProjection_apply]
  rfl

theorem oldJetProjection_labelled {g : Geometry} {r : ℝ} {n : ℕ}
    {u : Jet g (n+1)} (hu : u ∈ formDomain g r (n+1) univ false) :
    oldJetProjection g n u ∈ formDomain g r (n+1) univ false := by
  simp only [oldJetProjection, smul_apply, sum_apply]
  apply (THW005.domainSubmodule g r (n+1) univ false).smul_mem
  exact (THW005.domainSubmodule g r (n+1) univ false).sum_mem fun π _ =>
    ACAL28.permutationJet_domain g r (n+1) (ARM.fixZero n π) hu

theorem oldJetProjection_distinguished {g : Geometry} {r : ℝ} {n : ℕ}
    {u : Jet g (n+1)} (hu : u ∈ formDomain g r (n+1) univ false) :
    oldJetProjection g n u ∈ distinguishedDomain g r n := by
  refine ⟨oldJetProjection_labelled hu, fun π => ?_⟩
  apply (ARM11.oldLabel_invariant_iff _ π).mpr
  rw [oldJetProjection_fst]
  exact oldProjection_invariant g π u.1

theorem oldProjection_eigenvector {g : Geometry} {r : ℝ} {n : ℕ}
    {u : Jet g (n+1)} (hu : u ∈ distinguishedDomain g r n) :
    oldProjection g n u.1 = u.1 :=
  oldProjection_eq_self g _ fun π => (ARM11.oldLabel_invariant_iff _ π).mp (hu.2 π)

theorem oldProjection_carrier {g : Geometry} {r : ℝ} {n : ℕ}
    {f : Scalar g (n+1)} (hf : f ∈ scalarCarrier g r (n+1) false) :
    oldProjection g n f ∈ distinguishedCarrier g r n := by
  apply map_mem_closure (oldProjection g n).continuous hf
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨oldJetProjection g n u, oldJetProjection_distinguished hu,
    oldJetProjection_fst g n u⟩

theorem particleSum_permutation {j : ℕ} (W : Point → ℝ)
    (π : Equiv.Perm (Fin j)) (X : Config j) :
    particleSum W (THW079.permuteConfig π X) = particleSum W X :=
  Equiv.sum_comp π (fun i => W (X i))

theorem formPair_permutation {g : Geometry} {j : ℕ} (W : Point → ℝ)
    (π : Equiv.Perm (Fin j)) (u v : Jet g j) :
    formPair W (ACAL28.permutationJet g π u) (ACAL28.permutationJet g π v) =
      formPair W u v := by
  unfold formPair
  congr 1
  · exact ACAL28.kineticInner_permutation g π u v
  · have he : (fun X => (particleSum W X : ℂ) *
        star ((THW079.permutationCLM g π u.1) X) *
          (THW079.permutationCLM g π v.1) X) =ᵐ[configLaw g j]
        (fun X => (particleSum W (THW079.permuteConfig π X) : ℂ) *
          star (u.1 (THW079.permuteConfig π X)) * v.1 (THW079.permuteConfig π X)) := by
      filter_upwards [THW079.coe_permutationCLM g π u.1,
        THW079.coe_permutationCLM g π v.1] with X hX hY
      rw [hX, hY, particleSum_permutation]
    exact (integral_congr_ae he).trans
      ((THW079.permuteConfig_preserving g π).integral_comp
        (OAI.HardSphere.permuteLift π).toHomeomorph.measurableEmbedding
        (fun X => (particleSum W X : ℂ) * star (u.1 X) * v.1 X))

theorem old_permutationJet_fixed {g : Geometry} {r : ℝ} {n : ℕ}
    {u : Jet g (n+1)} (hu : u ∈ distinguishedDomain g r n)
    (π : Equiv.Perm (Fin n)) :
    ACAL28.permutationJet g (ARM.fixZero n π) u = u := by
  apply ACAL28.form_jet_ext
    (ACAL28.permutationJet_domain g r (n+1) (ARM.fixZero n π) hu.1) hu.1
  exact (ARM11.oldLabel_invariant_iff _ π).mp (hu.2 π)

theorem oldJetProjection_pair {g : Geometry} {r : ℝ} {n : ℕ}
    {W : Point → ℝ} (hW : boundedField W) (u : Jet g (n+1))
    {v : Jet g (n+1)} (hv : v ∈ distinguishedDomain g r n) :
    formPair W (oldJetProjection g n u) v = formPair W u v := by
  have hπ (π : Equiv.Perm (Fin n)) :
      formPair W (ACAL28.permutationJet g (ARM.fixZero n π) u) v = formPair W u v := by
    calc
      _ = formPair W (ACAL28.permutationJet g (ARM.fixZero n π) u)
          (ACAL28.permutationJet g (ARM.fixZero n π) v) := by
        rw [old_permutationJet_fixed hv π]
      _ = _ := formPair_permutation W _ _ _
  rw [THX001.formPair_star]
  simp only [oldJetProjection, smul_apply, sum_apply]
  rw [THW005.formPair_smul_right, THW005.formPair_sum_right hW]
  simp only [star_mul, star_sum, ← THX001.formPair_star W, hπ,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    star_inv₀, star_natCast, nsmul_eq_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]

theorem distinguished_weak_labelled {g : Geometry} {r : ℝ} {n : ℕ}
    {W : Point → ℝ} (hW : boundedField W) {a : ℝ} {v : Jet g (n+1)}
    (hv : v ∈ distinguishedDomain g r n)
    (he : ∀ u ∈ distinguishedDomain g r n,
      formPair W u v = (a : ℂ) * inner ℂ u.1 v.1) :
    ∀ u ∈ formDomain g r (n+1) univ false,
      formPair W u v = (a : ℂ) * inner ℂ u.1 v.1 := by
  intro u hu
  have h := he _ (oldJetProjection_distinguished hu)
  rw [oldJetProjection_pair hW u hv, oldJetProjection_fst,
    oldProjection_inner, oldProjection_eigenvector hv] at h
  exact h

end SFLean.Full.W.RESID328
