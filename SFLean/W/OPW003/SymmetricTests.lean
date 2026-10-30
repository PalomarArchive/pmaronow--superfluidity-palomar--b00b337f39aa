module

public import OAI.Analysis.HardSphere.Geometry.FirstVariation
public import OAI.Analysis.HardSphere.FormDomain.DirichletScalarInjective

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set OAI.HardSphere
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.OPW003

def symmetricTestJets (N : ℕ) (L : Length) (a : ℝ) : Set (Jet N L) :=
  {u | ∃ f : SmoothTest N L a,
    (∀ (σ : Equiv.Perm (Fin N)) X,
      f.toFun (permuteConfiguration σ X) = f.toFun X) ∧ f.jet = u}

lemma symmetric_test_bosonic {N : ℕ} {L : Length} {a : ℝ}
    (f : SmoothTest N L a)
    (hf : ∀ (σ : Equiv.Perm (Fin N)) X,
      f.toFun (permuteConfiguration σ X) = f.toFun X) : bosonic f.jet.1 := by
  intro σ
  have hp := (measurePreserving_permute (L := L) σ).quasiMeasurePreserving.ae_eq_comp
    (MemLp.coeFn_toLp f.memLp)
  filter_upwards [hp, MemLp.coeFn_toLp f.memLp] with X hX hY
  exact hX.trans ((hf σ X).trans hY.symm)

lemma isClosed_bosonic (N : ℕ) (L : Length) :
    IsClosed {ψ : ScalarL2 N L | bosonic ψ} := by
  have he : {ψ : ScalarL2 N L | bosonic ψ} =
      ⋂ σ : Equiv.Perm (Fin N), {ψ | permutationPullback σ ψ = ψ} := by
    ext ψ
    simp only [mem_iInter, mem_ofPred_eq, bosonic_iff_pullback]
  rw [he]
  apply isClosed_iInter
  intro σ
  exact isClosed_eq
    (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_permute σ)).continuous
    continuous_id

lemma isClosed_groundForm (N : ℕ) (L : Length) (a : ℝ) :
    IsClosed (groundFormSubmodule N L a : Set (Jet N L)) := by
  have he : (groundFormSubmodule N L a : Set (Jet N L)) =
      dirichletDomain N L a ∩ {u | bosonic u.1} := by
    ext u
    exact mem_groundFormSubmodule
  rw [he]
  exact isClosed_closure.inter ((isClosed_bosonic N L).preimage continuous_fst)

lemma exists_sum_test {ι : Type*} {N : ℕ} {L : Length} {a : ℝ}
    (s : Finset ι) (f : ι → SmoothTest N L a) :
    ∃ g : SmoothTest N L a, g.toFun = ∑ i ∈ s, (f i).toFun ∧
      g.jet = ∑ i ∈ s, (f i).jet := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨SmoothTest.zero N L a, by simp [SmoothTest.zero], by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg, hj⟩ := ih
    exact ⟨(f i).add g, by simp [SmoothTest.add, hi, hg], by simp [hi, hj]⟩

def jetAverage {N : ℕ} {L : Length} (u : Jet N L) : Jet N L :=
  (Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin N), permutationJet σ u

lemma continuous_jetAverage (N : ℕ) (L : Length) :
    Continuous (jetAverage (N := N) (L := L)) := by
  exact (continuous_finsetSum Finset.univ
    (fun σ _ => (permutationJet (N := N) (L := L) σ).continuous)).const_smul
      (Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹

lemma exists_average_test {N : ℕ} {L : Length} {a : ℝ} (f : SmoothTest N L a) :
    ∃ g : SmoothTest N L a,
      (∀ (τ : Equiv.Perm (Fin N)) X,
        g.toFun (permuteConfiguration τ X) = g.toFun X) ∧
      g.jet = jetAverage f.jet := by
  classical
  obtain ⟨g, hg, hj⟩ := exists_sum_test Finset.univ (fun σ => f.permute σ)
  have hsym (τ : Equiv.Perm (Fin N)) (X : Configuration N L) :
      g.toFun (permuteConfiguration τ X) = g.toFun X := by
    rw [hg]
    simp only [Finset.sum_apply, SmoothTest.permute, Function.comp_apply]
    exact Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ => f.toFun (permuteConfiguration σ X))
  refine ⟨g.smul (Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹, ?_, ?_⟩
  · intro τ X
    simp only [SmoothTest.smul, Pi.smul_apply, hsym]
  · simp only [SmoothTest.jet_smul, hj, SmoothTest.jet_permute, jetAverage]

lemma jetAverage_eq_self {N : ℕ} {L : Length} {a : ℝ} {u : Jet N L}
    (hu : u ∈ dirichletDomain N L a) (hb : bosonic u.1) : jetAverage u = u := by
  have hp (σ : Equiv.Perm (Fin N)) : permutationJet σ u = u :=
    dirichlet_scalar_injective (permutationJet_mem_domain σ hu) hu
      ((bosonic_iff_pullback u.1).mp hb σ)
  simp only [jetAverage, hp, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

lemma closure_symmetricTestJets (N : ℕ) (L : Length) (a : ℝ) :
    closure (symmetricTestJets N L a) =
      (groundFormSubmodule N L a : Set (Jet N L)) := by
  apply Subset.antisymm
  · apply closure_minimal _ (isClosed_groundForm N L a)
    rintro u ⟨f, hf, rfl⟩
    exact mem_groundFormSubmodule.mpr
      ⟨subset_closure ⟨f, rfl⟩, symmetric_test_bosonic f hf⟩
  · intro u hu
    obtain ⟨hd, hb⟩ := mem_groundFormSubmodule.mp hu
    have hm : jetAverage u ∈ closure (symmetricTestJets N L a) := by
      apply map_mem_closure (continuous_jetAverage N L) hd
      rintro _ ⟨f, rfl⟩
      obtain ⟨g, hg, hj⟩ := exists_average_test f
      exact ⟨g, hg, hj⟩
    rwa [jetAverage_eq_self hd hb] at hm

end SFLean.Full.W.OPW003
