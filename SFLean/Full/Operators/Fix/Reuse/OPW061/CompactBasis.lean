module

public import SFLean.Full.Operators.Fix.Reuse.OPW061.Enumeration

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology
open SFLean.Full.Operators

namespace SFLean.Full.Operators.Fix.Reuse.OPW061

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Injective scalar projection on arbitrarily large form subspaces forces infinite dimension. -/
theorem physical_not_finiteDimensional (D : Set (FormJet H ι))
    (hinf : InfiniteFormDimensionStatement D) :
    ¬ FiniteDimensional ℂ (physicalSpace D) := by
  intro hfd
  obtain ⟨E, hEfd, hE, hED, hinj⟩ := hinf (Module.finrank ℂ (physicalSpace D))
  let J : FormJet H ι →ₗ[ℂ] H :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => H) none).toLinearMap
  let A : E →ₗ[ℂ] physicalSpace D := (J.comp E.subtype).codRestrict _ (by
    intro x
    exact (Submodule.span ℂ (scalar '' D)).le_topologicalClosure
      (Submodule.subset_span ⟨x, hED x.property, rfl⟩))
  have hAi : Function.Injective A := by
    intro x y h
    apply Subtype.ext
    exact hinj x.property y.property (congrArg Subtype.val h)
  have hle := LinearMap.finrank_le_finrank_of_injective hAi
  rw [hE] at hle
  exact (Nat.not_succ_le_self _) hle

/-- Ordered eigenvectors when the physical carrier is complete. -/
theorem compactBasisEnumeration_on_complete_carrier
    (hresolution : CompactResolutionStatement (H := H))
    (D : Set (FormJet H ι)) [CompleteSpace (physicalSpace D)]
    (R : physicalSpace D →L[ℂ] physicalSpace D)
    (hinf : InfiniteFormDimensionStatement D) (hcompact : IsCompactOperator R)
    (hsym : R.IsSymmetric) (hinj : Function.Injective R)
    (hpos : ∀ f, 0 ≤ (inner ℂ f (R f)).re) :
    ∃ r e, IsResolventEigenbasis D R r e := by
  classical
  obtain ⟨htotal, hfinite⟩ := hresolution (physicalSpace D) R hcompact hsym
  have hzero : Module.End.eigenspace R.toLinearMap 0 = ⊥ := by
    rw [Module.End.eigenspace_zero, LinearMap.ker_eq_bot]
    exact hinj
  have hfd (z : ℂ) : FiniteDimensional ℂ (Module.End.eigenspace R.toLinearMap z) := by
    by_cases hz : z = 0
    · subst z
      rw [hzero]
      infer_instance
    · exact hfinite z hz
  let b (z : ℂ) := stdOrthonormalBasis ℂ (Module.End.eigenspace R.toLinearMap z)
  let I := Σ z : ℂ, Fin (Module.finrank ℂ (Module.End.eigenspace R.toLinearMap z))
  let v : I → physicalSpace D := fun i => b i.1 i.2
  have hv : Orthonormal ℂ v :=
    hsym.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal (fun z => (b z).orthonormal)
  have he (i : I) : R (v i) = i.1 • v i :=
    Module.End.mem_eigenspace_iff.mp (b i.1 i.2).property
  have hnonzero (i : I) : v i ≠ 0 := hv.ne_zero i
  have hreal (i : I) : (i.1.re : ℂ) = i.1 := by
    apply Complex.conj_eq_iff_re.mp
    exact hsym.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨(b i.1 i.2).property, hnonzero i⟩)
  let w : I → ℝ := fun i => i.1.re
  have hew (i : I) : R (v i) = (w i : ℂ) • v i := by
    rw [show (w i : ℂ) = i.1 from hreal i]
    exact he i
  have hw (i : I) : 0 < w i := by
    have hnn : 0 ≤ w i := eigenvalue_nonneg_of_nonneg (𝕜 := ℂ) (T := R.toLinearMap)
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr (hew i), hnonzero i⟩) hpos
    refine lt_of_le_of_ne hnn ?_
    intro hi
    have hz : R (v i) = R 0 := by simp [hew i, ← hi]
    exact hnonzero i (hinj hz)
  have hsp (z : ℂ) : Module.End.eigenspace R.toLinearMap z ≤
      Submodule.span ℂ (Set.range v) := by
    intro x hx
    have hxsum := congrArg (fun y : Module.End.eigenspace R.toLinearMap z =>
      (y : physicalSpace D)) ((b z).sum_repr ⟨x, hx⟩)
    have hxsum' : (∑ j, (b z).repr ⟨x, hx⟩ j • (b z j : physicalSpace D)) = x := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hxsum
    rw [← hxsum']
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨z, j⟩, rfl⟩)
  have hdense : Dense ((Submodule.span ℂ (Set.range v)).carrier) := by
    apply (Submodule.dense_iff_topologicalClosure_eq_top
      (s := Submodule.span ℂ (Set.range v))).mpr
    apply top_unique
    rw [← htotal]
    exact Submodule.topologicalClosure_mono (iSup_le hsp)
  have hI : Infinite I := by
    by_contra h
    have : Finite I := not_infinite_iff_finite.mp h
    have hspanfd := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
    have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
      rw [← (Submodule.closed_of_finiteDimensional
        (Submodule.span ℂ (Set.range v))).submodule_topologicalClosure_eq]
      exact Submodule.dense_iff_topologicalClosure_eq_top.mp hdense
    have hfdtop : FiniteDimensional ℂ (⊤ : Submodule ℂ (physicalSpace D)) :=
      hspan ▸ hspanfd
    have hfdphysical : FiniteDimensional ℂ (physicalSpace D) :=
      FiniteDimensional.of_injective (Submodule.topEquiv.symm.toLinearMap)
        (Submodule.topEquiv.symm.injective)
    exact physical_not_finiteDimensional D hinf hfdphysical
  have hlevels := compact_finite_levels R hcompact v hv w hw hew
  obtain ⟨p, hp⟩ := exists_sorted_enumeration w hw hlevels
  refine ⟨w ∘ p, v ∘ p, hv.comp p p.injective, ?_, fun k => hw (p k), hp,
    finite_levels_tendsto_zero w hw hlevels p p.injective, fun k => hew (p k)⟩
  have hrange : Set.range (v ∘ p) = Set.range v := by
    rw [Set.range_comp, p.surjective.range_eq, Set.image_univ]
  simpa only [hrange] using hdense

end SFLean.Full.Operators.Fix.Reuse.OPW061
