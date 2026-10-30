module

public import SFLean.Full.Contrib.HFKA.Nodes
public import SFLean.W.OPW010.Symmetrization
public import SFLean.W.OPW006.ContainerTestLinearity

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA07
open Operators Contrib.BHYP

variable {N : ℕ}

theorem container_domain_le_labelled (U : Set R3) (a : ℝ) :
    containerFormDomain N U a ⊆
      euclideanFormDomain (Direction N) (containerAllowed N U a) := by
  apply closure_mono
  rintro u ⟨f, hf, hc, hs, _, hLp, hd, rfl⟩
  exact ⟨f, hf, hc, hs, hLp, hd, rfl⟩

theorem container_carrier_le_labelled (U : Set R3) (a : ℝ) :
    containerSpace N U a ≤
      physicalSpace (euclideanFormDomain (Direction N) (containerAllowed N U a)) :=
  Submodule.topologicalClosure_mono
    (Submodule.span_mono (image_mono (container_domain_le_labelled U a)))

theorem smooth_memLp {f : Ambient N → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : MemLp f 2 (ambientLaw N) := by
  let : Measure.IsAddHaarMeasure (ambientLaw N) := by unfold ambientLaw; infer_instance
  exact hf.continuous.memLp_of_hasCompactSupport hc

def testJet (f : Ambient N → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContainerJet N :=
  makeJet ((smooth_memLp hf hc).toLp f)
    (fun p => (OPW010.compact_smooth_gradient_memLp hf hc p).toLp (ambientDerivative N f p))

theorem testJet_congr {f g : Ambient N → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (h : f = g) : testJet f hf hc = testJet g hg hgc := by subst g; rfl

theorem testJet_add {f g : Ambient N → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    testJet (f + g) (hf.add hg) (hc.add hgc) = testJet f hf hc + testJet g hg hgc := by
  apply PiLp.ext
  intro p
  cases p with
  | none => exact MemLp.toLp_add (smooth_memLp hf hc) (smooth_memLp hg hgc)
  | some p =>
    change (OPW010.compact_smooth_gradient_memLp (hf.add hg) (hc.add hgc) p).toLp _ =
      (OPW010.compact_smooth_gradient_memLp hf hc p).toLp _ +
      (OPW010.compact_smooth_gradient_memLp hg hgc p).toLp _
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun X =>
      congrFun (OPW006.ambientDerivative_add hf hg p) X)

theorem testJet_zero : testJet (0 : Ambient N → ℂ) contDiff_const HasCompactSupport.zero = 0 := by
  apply PiLp.ext
  intro p
  cases p <;> simp [testJet, makeJet, OPW006.ambientDerivative_zero]

theorem testJet_smul {f : Ambient N → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (c : ℂ) :
    testJet (c • f) (hf.const_smul c) hc.smul_left = c • testJet f hf hc := by
  have hcc : HasCompactSupport (c • f) := hc.smul_left
  apply PiLp.ext
  intro p
  cases p with
  | none => exact MemLp.toLp_const_smul c (smooth_memLp hf hc)
  | some p =>
    change (OPW010.compact_smooth_gradient_memLp (hf.const_smul c) hcc p).toLp
      (ambientDerivative N (c • f) p) =
      c • (OPW010.compact_smooth_gradient_memLp hf hc p).toLp (ambientDerivative N f p)
    calc
      _ = ((OPW010.compact_smooth_gradient_memLp hf hc p).const_smul c).toLp
          (c • ambientDerivative N f p) :=
        MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun X =>
          congrFun (OPW006.ambientDerivative_smul hf c p) X)
      _ = _ := MemLp.toLp_const_smul c _

theorem testJet_sum {α : Type*} (s : Finset α) (f : α → Ambient N → ℂ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hc : ∀ i, HasCompactSupport (f i)) :
    testJet (∑ i ∈ s, f i) (by simpa only [← Finset.sum_apply] using (ContDiff.sum (s := s) fun i _ => hf i))
      (HasCompactSupport.finset_sum fun i _ => hc i) = ∑ i ∈ s, testJet (f i) (hf i) (hc i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (testJet_zero (N := N))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [testJet_add (hf i) (hc i)
      (by simpa only [← Finset.sum_apply] using (ContDiff.sum (s := s) fun j _ => hf j))
      (HasCompactSupport.finset_sum fun j _ => hc j), ih]

def permuteJet (σ : Equiv.Perm (Fin N)) (u : ContainerJet N) : ContainerJet N :=
  makeJet (OPW010.permutationPullback σ (scalar u))
    (fun p => OPW010.permutationPullback σ (gradient u (σ.symm p.1, p.2)))

theorem continuous_permuteJet (σ : Equiv.Perm (Fin N)) :
    Continuous (permuteJet σ) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro p
  cases p with
  | none => exact (OPW010.permutationPullback σ).continuous.comp (PiLp.continuous_apply 2 _ none)
  | some p =>
    exact (OPW010.permutationPullback σ).continuous.comp
      (PiLp.continuous_apply 2 _ (some (σ.symm p.1, p.2)))

theorem permutation_basis (σ : Equiv.Perm (Fin N)) (p : Direction N) :
    OPW010.permutation σ (EuclideanSpace.basisFun (Direction N) ℝ p) =
      EuclideanSpace.basisFun (Direction N) ℝ (σ.symm p.1, p.2) := by
  ext q
  simp [OPW010.permutation_apply, ambientPermute, EuclideanSpace.basisFun_apply,
    Prod.ext_iff, Equiv.apply_eq_iff_eq_symm_apply, and_comm]

theorem derivative_permute {f : Ambient N → ℂ} (hf : ContDiff ℝ ∞ f)
    (σ : Equiv.Perm (Fin N)) (p : Direction N) (X : Ambient N) :
    ambientDerivative N (f ∘ ambientPermute σ) p X =
      ambientDerivative N f (σ.symm p.1, p.2) (ambientPermute σ X) := by
  change fderiv ℝ (f ∘ OPW010.permutation σ) X _ = _
  rw [fderiv_comp X (hf.differentiable (by simp)).differentiableAt
    (OPW010.permutation σ).differentiableAt,
    (OPW010.permutation σ).fderiv]
  change fderiv ℝ f (ambientPermute σ X) (OPW010.permutation σ _) = _
  rw [permutation_basis]
  rfl

theorem permuteJet_testJet {f : Ambient N → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (σ : Equiv.Perm (Fin N)) :
    permuteJet σ (testJet f hf hc) =
      testJet (f ∘ ambientPermute σ)
        (hf.comp (OPW010.permutation σ).toContinuousLinearEquiv.contDiff)
        (hc.comp_homeomorph (OPW010.permutation σ).toHomeomorph) := by
  apply PiLp.ext
  intro p
  cases p with
  | none =>
    apply Lp.ext
    exact (OPW010.coeFn_permutationPullback σ _).trans
      (((OPW010.permutation_preserves σ).quasiMeasurePreserving.ae_eq_comp
        (smooth_memLp hf hc).coeFn_toLp).trans (smooth_memLp
          (hf.comp (OPW010.permutation σ).toContinuousLinearEquiv.contDiff)
          (hc.comp_homeomorph (OPW010.permutation σ).toHomeomorph)).coeFn_toLp.symm)
  | some p =>
    apply Lp.ext
    filter_upwards [OPW010.coeFn_permutationPullback σ
        ((OPW010.compact_smooth_gradient_memLp hf hc (σ.symm p.1, p.2)).toLp _),
      (OPW010.permutation_preserves σ).quasiMeasurePreserving.ae_eq_comp
        (OPW010.compact_smooth_gradient_memLp hf hc (σ.symm p.1, p.2)).coeFn_toLp,
      (OPW010.compact_smooth_gradient_memLp
        (hf.comp (OPW010.permutation σ).toContinuousLinearEquiv.contDiff)
        (hc.comp_homeomorph (OPW010.permutation σ).toHomeomorph) p).coeFn_toLp]
      with X h1 h2 h3
    exact h1.trans (h2.trans ((derivative_permute hf σ p X).symm.trans h3.symm))

def averageJet (u : ContainerJet N) : ContainerJet N :=
  (Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹ • ∑ σ, permuteJet σ u

theorem continuous_averageJet : Continuous (averageJet (N := N)) := by
  unfold averageJet
  exact (continuous_finsetSum Finset.univ fun σ _ => continuous_permuteJet (N := N) σ).const_smul
    (Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹

theorem averageJet_core (U : Set R3) (a : ℝ) (hU : IsOpen U)
    {u : ContainerJet N}
    (hu : u ∈ euclideanSmoothJets (Direction N) (containerAllowed N U a)) :
    averageJet u ∈ containerSmoothJets N U a := by
  rcases hu with ⟨f, hf, hc, hs, hLp, hd, rfl⟩
  let F : Ambient N → ℂ := ∑ σ : Equiv.Perm (Fin N), f ∘ ambientPermute σ
  have hF : ContDiff ℝ ∞ F := by
    convert (ContDiff.sum (s := Finset.univ) fun σ _ =>
      hf.comp (OPW010.permutation σ).toContinuousLinearEquiv.contDiff) using 1
    ext X
    simp only [F, Finset.sum_apply, Function.comp_apply]
    apply Finset.sum_congr rfl
    intro σ _
    rfl
  have hFc : HasCompactSupport F := HasCompactSupport.finset_sum fun σ _ =>
    hc.comp_homeomorph (OPW010.permutation σ).toHomeomorph
  have hFs : tsupport F ⊆ containerAllowed N U a := by
    let C := ⋃ σ : Equiv.Perm (Fin N), (ambientPermute σ) ⁻¹' tsupport f
    have hC : IsClosed C := isClosed_iUnion_of_finite fun σ =>
      (isClosed_tsupport f).preimage (OPW010.permutation σ).continuous
    have hsupport : Function.support F ⊆ C := by
      intro X hX
      by_contra hnot
      apply hX
      simp only [F, Finset.sum_apply, Function.comp_apply]
      apply Finset.sum_eq_zero
      intro σ _
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hnot (mem_iUnion.mpr ⟨σ, h⟩)
    apply (closure_minimal hsupport hC).trans
    intro X hX
    rcases mem_iUnion.mp hX with ⟨σ, hσ⟩
    exact ((containerGeometry N U a hU).2 σ X).mpr (hs hσ)
  have hFi (τ : Equiv.Perm (Fin N)) (X : Ambient N) : F (ambientPermute τ X) = F X := by
    simp only [F, Finset.sum_apply, Function.comp_apply, OPW010.permute_comp]
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => f (ambientPermute σ X))
  let c : ℂ := (Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹
  have ht : testJet (c • F) (hF.const_smul c) hFc.smul_left ∈ containerSmoothJets N U a := by
    refine ⟨c • F, hF.const_smul c, hFc.smul_left,
      (tsupport_smul_subset_right (fun _ => c) F).trans hFs, ?_,
      smooth_memLp (hF.const_smul c) hFc.smul_left,
      OPW010.compact_smooth_gradient_memLp (hF.const_smul c) hFc.smul_left, rfl⟩
    intro σ X
    simp only [Pi.smul_apply, hFi]
  change averageJet (testJet f hf hc) ∈ containerSmoothJets N U a
  convert ht using 1
  rw [testJet_smul hF hFc c]
  rw [testJet_sum Finset.univ (fun σ : Equiv.Perm (Fin N) => f ∘ ambientPermute σ)
    (fun σ => hf.comp (OPW010.permutation σ).toContinuousLinearEquiv.contDiff)
    (fun σ => hc.comp_homeomorph (OPW010.permutation σ).toHomeomorph)]
  simp only [averageJet, permuteJet_testJet]
  rfl

theorem labelled_scalar_lift (U : Set R3) (a : ℝ) (hU : IsOpen U)
    {u : ContainerJet N}
    (hu : u ∈ euclideanFormDomain (Direction N) (containerAllowed N U a))
    (hi : ∀ σ : Equiv.Perm (Fin N), OPW010.permutationPullback σ (scalar u) = scalar u) :
    ∃ v ∈ containerFormDomain N U a, scalar v = scalar u := by
  refine ⟨averageJet u, ?_, ?_⟩
  · exact map_mem_closure continuous_averageJet hu (fun _ hv => averageJet_core U a hU hv)
  · change ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) none)
      ((Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹ • ∑ σ, permuteJet σ u)) = _
    rw [map_smul, map_sum]
    change (Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹ •
      ∑ σ, OPW010.permutationPullback σ (scalar u) = scalar u
    simp only [hi, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

end SFLean.Full.W.HFKA07
