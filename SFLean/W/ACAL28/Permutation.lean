module

public import SFLean.W.THW079.FillingMap
public import SFLean.W.THW018.Symmetry
public import SFLean.W.THW019.FormLinearity
public import SFLean.W.THW021.ScalarInjectivity

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL28
open Thermal.Energy Thermal.Spatial THW079

def permutationJet (g : Geometry) {j : ℕ} (π : Equiv.Perm (Fin j)) :
    Jet g j →L[ℂ] Jet g j :=
  ((permutationCLM g π).comp (ContinuousLinearMap.fst ℂ _ _)).prod
    (ContinuousLinearMap.pi fun p : Direction j =>
      (permutationCLM g π).comp
        ((ContinuousLinearMap.proj (π.symm p.1, p.2)).comp
          (ContinuousLinearMap.snd ℂ _ _)))

theorem permutationJet_core (g : Geometry) (r : ℝ) (j : ℕ)
    (π : Equiv.Perm (Fin j)) {u : Jet g j}
    (hu : u ∈ smoothCore g r j univ false) :
    permutationJet g π u ∈ smoothCore g r j univ false := by
  obtain ⟨f, hf, hp, hc, hs, _, hLp, hd, rfl⟩ := hu
  let F := f ∘ OAI.HardSphere.permuteLift π
  have hF : MemLp F 2 (configLaw g j) :=
    hLp.comp_measurePreserving (permuteConfig_preserving g π)
  have hDF (p : Direction j) : derivative j F p =
      derivative j f (π.symm p.1, p.2) ∘ OAI.HardSphere.permuteLift π :=
    THW018.derivative_reindex j (hf.differentiable (by simp)) π p
  have hD (p : Direction j) : MemLp (derivative j F p) 2 (configLaw g j) := by
    rw [hDF]
    exact (hd _).comp_measurePreserving (permuteConfig_preserving g π)
  refine ⟨F, hf.comp (OAI.HardSphere.permuteLift π).contDiff, ?_, ?_, ?_,
    by simp, hF, hD, ?_⟩
  · cases g with
    | container U => trivial
    | torus L =>
      intro z X
      exact hp (fun i c => z (π i) c) (fun i => X (π i))
  · cases g with
    | torus L => trivial
    | container U =>
      exact hc.comp_isClosedEmbedding
        (OAI.HardSphere.permuteLift π).toHomeomorph.isClosedEmbedding
  · intro X hX
    apply (THW018.allowed_reindex g r j π X).mp
    exact hs (tsupport_comp_subset_preimage f
      (OAI.HardSphere.permuteLift π).continuous hX)
  · apply Prod.ext
    · apply Lp.ext
      exact (coe_permutationCLM g π (hLp.toLp f)).trans
        (((permuteConfig_preserving g π).quasiMeasurePreserving.ae_eq_comp
          hLp.coeFn_toLp).trans hF.coeFn_toLp.symm)
    · funext p
      apply Lp.ext
      exact (coe_permutationCLM g π ((hd _).toLp _)).trans
        (((permuteConfig_preserving g π).quasiMeasurePreserving.ae_eq_comp
          (hd _).coeFn_toLp).trans
          (by
            filter_upwards [(hD p).coeFn_toLp] with X hX
            change derivative j f _ (permuteConfig π X) = _
            rw [hX, hDF p]
            rfl))

theorem permutationJet_domain (g : Geometry) (r : ℝ) (j : ℕ)
    (π : Equiv.Perm (Fin j)) {u : Jet g j}
    (hu : u ∈ formDomain g r j univ false) :
    permutationJet g π u ∈ formDomain g r j univ false :=
  map_mem_closure (permutationJet g π).continuous hu
    (fun _ hv => permutationJet_core g r j π hv)

theorem form_jet_ext {g : Geometry} {r : ℝ} {j : ℕ} {b : Bool}
    {u v : Jet g j} (hu : u ∈ formDomain g r j univ b)
    (hv : v ∈ formDomain g r j univ b) (h : u.1 = v.1) : u = v := by
  have hsub : u - v ∈ formDomain g r j univ b :=
    (THW019.formSubmodule g r j univ b).sub_mem hu hv
  have hz := THW021.form_derivative_zero_of_scalar_zero g r j univ b (u-v) hsub
    (by simp [h])
  exact Prod.ext h (sub_eq_zero.mp hz)

def sumPermutationJet (g : Geometry) (j : ℕ) : Jet g j →L[ℂ] Jet g j :=
  ∑ π : Equiv.Perm (Fin j), permutationJet g π

theorem sumPermutationJet_fst (g : Geometry) (j : ℕ) (u : Jet g j) :
    (sumPermutationJet g j u).1 =
      ∑ π : Equiv.Perm (Fin j), permutationCLM g π u.1 := by
  change (ContinuousLinearMap.fst ℂ _ _) _ = _
  simp only [sumPermutationJet, _root_.sum_apply, map_sum]
  rfl

theorem sumPermutationJet_core (g : Geometry) (r : ℝ) (j : ℕ)
    {u : Jet g j} (hu : u ∈ smoothCore g r j univ false) :
    sumPermutationJet g j u ∈ smoothCore g r j univ true := by
  have hsum : sumPermutationJet g j u ∈ smoothCore g r j univ false := by
    change sumPermutationJet g j u ∈ THW019.smoothCoreSubmodule g r j univ false
    simpa only [sumPermutationJet, _root_.sum_apply] using
      (THW019.smoothCoreSubmodule g r j univ false).sum_mem
        (fun π _ => permutationJet_core g r j π hu)
  obtain ⟨v, hv, he⟩ := THW018.sum_reindex_mem_symmetric_core g r j hu
  have hvs : v.1 = (sumPermutationJet g j u).1 := by
    rw [sumPermutationJet_fst]
    exact he
  have heq := form_jet_ext
    (bosonicDomain_subset_labelled g r j univ (subset_closure hv))
    (subset_closure hsum) hvs
  exact heq ▸ hv

theorem sumPermutationJet_domain (g : Geometry) (r : ℝ) (j : ℕ)
    {u : Jet g j} (hu : u ∈ formDomain g r j univ false) :
    sumPermutationJet g j u ∈ formDomain g r j univ true :=
  map_mem_closure (sumPermutationJet g j).continuous hu
    (fun _ hv => sumPermutationJet_core g r j hv)

end SFLean.Full.W.ACAL28
