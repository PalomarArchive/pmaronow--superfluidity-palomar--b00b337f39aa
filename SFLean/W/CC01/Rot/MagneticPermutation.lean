module

public import SFLean.W.CC01.Rot.JetPermutation

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.Operators
open SFLean.Full.W

theorem coefficient_permute (p : Problem) (σ : Equiv.Perm (Fin p.N))
    (X : State p) (d : Paths.Direction p.N) :
    coefficient p (torusPermute σ X) (σ.symm d.1, d.2) = coefficient p X d := by
  simp only [coefficient, torusPermute, Equiv.apply_symm_apply, Paths.representative]

attribute [local irreducible] MGX119.pullback jetPull coefficient Paths.representative

theorem magneticIntegrand_permute_ae (p : Problem) (hpi : PermutationInvariant p)
    (σ : Equiv.Perm (Fin p.N)) (v u : Jet p) :
    magneticIntegrand p (jetPull p σ v) (jetPull p σ u) =ᵐ[torusLaw p.N p.M]
      magneticIntegrand p v u ∘ torusPermute σ := by
  have hv0 := MGX119.pullback_ae p σ (scalar v)
  have hu0 := MGX119.pullback_ae p σ (scalar u)
  have hv1 := ae_all_iff.mpr (fun d : Paths.Direction p.N =>
    MGX119.pullback_ae p σ (Operators.gradient v (σ.symm d.1, d.2)))
  have hu1 := ae_all_iff.mpr (fun d : Paths.Direction p.N =>
    MGX119.pullback_ae p σ (Operators.gradient u (σ.symm d.1, d.2)))
  filter_upwards [hv0, hu0, hv1, hu1, hpi.2 σ] with X hvX huX hvD huD hV
  change magneticIntegrand p (jetPull p σ v) (jetPull p σ u) X =
    magneticIntegrand p v u (torusPermute σ X)
  simp only [magneticIntegrand, scalar_jetPull, gradient_jetPull, hvX, huX, hvD, huD]
  change p.potential (torusPermute σ X) = p.potential X at hV
  rw [hV]
  congr 1
  let F (d : Paths.Direction p.N) :=
    star (-Complex.I * Operators.gradient v d (torusPermute σ X) -
      (coefficient p (torusPermute σ X) d : ℂ) * scalar v (torusPermute σ X)) *
    (-Complex.I * Operators.gradient u d (torusPermute σ X) -
      (coefficient p (torusPermute σ X) d : ℂ) * scalar u (torusPermute σ X))
  calc
    _ = ∑ d : Paths.Direction p.N, F (σ.symm d.1, d.2) := by
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [F]
      rw [coefficient_permute]
    _ = _ := Equiv.sum_comp (σ.symm.prodCongr (Equiv.refl (Fin 3))) F

theorem magneticPair_permute (p : Problem) (hp : Valid p) (hpi : PermutationInvariant p)
    (σ : Equiv.Perm (Fin p.N)) (v u : Jet p) :
    magneticPair p (jetPull p σ v) (jetPull p σ u) = magneticPair p v u := by
  unfold magneticPair
  rw [integral_congr_ae (magneticIntegrand_permute_ae p hpi σ v u)]
  have hm := MGX119.permute_preserving p σ
  have hi : AEStronglyMeasurable (magneticIntegrand p v u)
      ((torusLaw p.N p.M).map (torusPermute σ)) := by
    rw [hm.map_eq]
    exact (MGX107.magneticIntegrand_integrable p hp v u).aestronglyMeasurable
  have h := integral_map hm.measurable.aemeasurable hi
  rw [hm.map_eq] at h
  exact h.symm

theorem jetPull_fixed (p : Problem) (hp : Valid p) (hpi : PermutationInvariant p)
    (σ : Equiv.Perm (Fin p.N)) {u : Jet p} (hu : u ∈ symFormDomain p) : jetPull p σ u = u := by
  have hul := MGX118.symFormDomain_subset_formDomain p hu
  have hs : scalar u ∈ physicalSpace (symFormDomain p) :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, rfl⟩)
  have hsym := ((MGX119.mem_supportedSymmetric p hp.2.1 (scalar u)).mp
    (MGX119.physicalSpace_le_supportedSymmetric p hp.2.1 hs)).2 σ
  apply (MGX081.R09LinearGraphStatement_holds p hp).2 (jetPull_mem p hpi σ hul) hul
  rw [scalar_jetPull]
  exact Lp.ext ((MGX119.pullback_ae p σ (scalar u)).trans hsym)

theorem magneticPair_pull_left (p : Problem) (hp : Valid p) (hpi : PermutationInvariant p)
    (σ : Equiv.Perm (Fin p.N)) (v : Jet p) {u : Jet p} (hu : u ∈ symFormDomain p) :
    magneticPair p (jetPull p σ v) u = magneticPair p v u := by
  have h := magneticPair_permute p hp hpi σ v u
  rwa [jetPull_fixed p hp hpi σ hu] at h

theorem inner_pull_left (p : Problem) (hp : Valid p) (hpi : PermutationInvariant p)
    (σ : Equiv.Perm (Fin p.N)) (v : Jet p) {u : Jet p} (hu : u ∈ symFormDomain p) :
    inner ℂ (scalar (jetPull p σ v)) (scalar u) = inner ℂ (scalar v) (scalar u) := by
  have h := (Lp.compMeasurePreservingₗᵢ ℂ _ (MGX119.permute_preserving p σ)).inner_map_map
    (scalar v) (scalar u)
  have hf := congrArg scalar (jetPull_fixed p hp hpi σ hu)
  rw [scalar_jetPull] at hf
  rw [scalar_jetPull]
  calc
    _ = inner ℂ (MGX119.pullback p σ (scalar v)) (MGX119.pullback p σ (scalar u)) := by
      rw [hf]
    _ = _ := by
      simpa only [MGX119.pullback, LinearIsometry.coe_toContinuousLinearMap] using h

theorem magneticPair_sum_left (p : Problem) (hp : Valid p) (v u : Jet p) :
    magneticPair p (jetSum p v) u =
      ∑ σ : Equiv.Perm (Fin p.N), magneticPair p (jetPull p σ v) u := by
  rw [MGX107.magneticPair_representation p hp, scalar_jetSum]
  simp only [MGX107.magneticPair_representation p hp, jetSum, sum_apply, map_sum,
    sum_inner, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [scalar_jetPull]

theorem inner_sum_left (p : Problem) (v u : Jet p) :
    inner ℂ (scalar (jetSum p v)) (scalar u) =
      ∑ σ : Equiv.Perm (Fin p.N), inner ℂ (scalar (jetPull p σ v)) (scalar u) := by
  rw [scalar_jetSum, sum_inner]
  simp only [scalar_jetPull]

end SFLean.Full.W.CC01.Rot
