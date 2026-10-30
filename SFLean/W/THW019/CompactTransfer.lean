module

public import SFLean.W.THW019.FormLinearity
public import SFLean.Full.Thermal.Energy.AnalyticLeaves
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.THW019

open SFLean.Full.Thermal.Energy

theorem totallyBounded_image_of_dist_eq {A E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] (s : Set A) (f : A → E) (h : A → F)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist (h x) (h y))
    (ht : TotallyBounded (h '' s)) : TotallyBounded (f '' s) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨t, hts, htf, hcover⟩ := exists_subset_image_finite_and.mp
    (Metric.finite_approx_of_totallyBounded ht ε hε)
  refine ⟨f '' t, htf.image f, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hdist⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem h hx))
  obtain ⟨y, hy, rfl⟩ := hz
  apply mem_iUnion₂.mpr
  refine ⟨f y, mem_image_of_mem f hy, ?_⟩
  change dist (f x) (f y) < ε
  rw [hd x hx y (hts hy)]
  exact hdist

theorem isCompact_closure_image_of_scalar_norm_preserving
    {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : Submodule ℂ E) (s : Set E) (hs : s ⊆ D)
    (P : E →L[ℂ] F) (Q : G →L[ℂ] H) (R : E →L[ℂ] G)
    (hnorm : ∀ u ∈ D, ‖Q (R u)‖ = ‖P u‖)
    (ht : TotallyBounded (Q '' (R '' s))) : IsCompact (closure (P '' s)) := by
  have hd : ∀ u ∈ s, ∀ v ∈ s, dist (P u) (P v) = dist (Q (R u)) (Q (R v)) := by
    intro u hu v hv
    simpa only [dist_eq_norm, map_sub] using (hnorm (u - v) (D.sub_mem (hs hu) (hs hv))).symm
  have htotal : TotallyBounded ((fun u => Q (R u)) '' s) := by
    simpa only [image_image, Function.comp_def] using ht
  exact (totallyBounded_image_of_dist_eq s P (fun u => Q (R u)) hd htotal).closure.isCompact_of_isClosed
    isClosed_closure

theorem container_compactEmbedding_of_leaves
    (hrellich : LocalRellichStatement) (hrestriction : ContainerRestrictionStatement)
    (U : Set Point) (hUopen : IsOpen U) (hUbounded : Bornology.IsBounded U)
    (r : ℝ) (j : ℕ) (b : Bool) :
    IsCompact (closure (Prod.fst ''
      {u : Jet (.container U) j | u ∈ formDomain (.container U) r j univ b ∧
        ‖u.1‖ ^ 2 + kinetic u ≤ 1})) := by
  obtain ⟨c, l, hl, _, R, hR⟩ := hrestriction U hUopen hUbounded r j
  let s : Set (Jet (.container U) j) :=
    {u | u ∈ formDomain (.container U) r j univ b ∧ ‖u.1‖ ^ 2 + kinetic u ≤ 1}
  let B : Set (CubeJet j c l) :=
    {u | u ∈ cubeH1 j c l ∧ ‖u.1‖ ^ 2 + ∑ p : Direction j, ‖u.2 p‖ ^ 2 ≤ 1}
  have hs : s ⊆ formSubmodule (.container U) r j univ false := by
    intro u hu
    exact formDomain_subset_labelled (.container U) r j univ b hu.1
  have hRB : R '' s ⊆ B := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hform, hnorm, hkinetic⟩ := hR u (hs hu)
    exact ⟨hform, by simpa only [hnorm, hkinetic] using hu.2⟩
  have htotal : TotallyBounded (Prod.fst '' (R '' s)) :=
    ((hrellich j c l hl).totallyBounded.subset subset_closure).subset
      (image_mono hRB)
  exact isCompact_closure_image_of_scalar_norm_preserving
    (formSubmodule (.container U) r j univ false) s hs
    (ContinuousLinearMap.fst ℂ _ _) (ContinuousLinearMap.fst ℂ _ _) R
    (fun u hu => (hR u hu).2.1) htotal

end SFLean.Full.W.THW019
