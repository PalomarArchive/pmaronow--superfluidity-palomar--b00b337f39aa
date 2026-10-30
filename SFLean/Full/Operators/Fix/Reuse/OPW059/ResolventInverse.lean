module

public import SFLean.Full.Operators.Representation

@[expose] public section

/-! A symmetric injective resolvent with dense range determines its weak operator. -/

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.Operators.Fix.Reuse.OPW059

section Inverse

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The operator `R⁻¹ - c I`, defined on the range of `R`. -/
def shiftedInverse (R : K →L[ℂ] K) (hi : Function.Injective R) (c : ℝ) :
    K →ₗ.[ℂ] K where
  domain := LinearMap.range R.toLinearMap
  toFun := (LinearEquiv.ofInjective R.toLinearMap hi).symm.toLinearMap -
    (c : ℂ) • (LinearMap.range R.toLinearMap).subtype

theorem shiftedInverse_graph_iff (R : K →L[ℂ] K) (hi : Function.Injective R)
    (c : ℝ) (x y : K) :
    (x, y) ∈ (shiftedInverse R hi c).graph ↔ R (y + (c : ℂ) • x) = x := by
  rw [LinearPMap.mem_graph_iff]
  let e := LinearEquiv.ofInjective R.toLinearMap hi
  change (∃ u : LinearMap.range R.toLinearMap,
    (u : K) = x ∧ e.symm u - (c : ℂ) • (u : K) = y) ↔ _
  constructor
  · rintro ⟨u, hu, hy⟩
    have hf : R (e.symm u) = (u : K) := LinearEquiv.ofInjective_symm_apply _ _
    rw [← hy, ← hu, sub_add_cancel, hf]
  · intro h
    let u : LinearMap.range R.toLinearMap := ⟨x, ⟨y + (c : ℂ) • x, h⟩⟩
    refine ⟨u, rfl, ?_⟩
    have hf : e.symm u = y + (c : ℂ) • x :=
      hi ((LinearEquiv.ofInjective_symm_apply _ u).trans h.symm)
    change e.symm u - (c : ℂ) • x = y
    rw [hf, add_sub_cancel_right]

theorem shiftedInverse_isSelfAdjoint [CompleteSpace K]
    (R : K →L[ℂ] K) (hi : Function.Injective R) (c : ℝ)
    (hs : R.IsSymmetric) (hd : DenseRange R) : IsSelfAdjoint (shiftedInverse R hi c) := by
  let A := shiftedInverse R hi c
  have hD : Dense (A.domain : Set K) := by
    simpa only [A, shiftedInverse, LinearMap.coe_range, ContinuousLinearMap.coe_coe,
      DenseRange] using hd
  have hc : (starRingEnd ℂ) (c : ℂ) = (c : ℂ) := by simp
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hD]
  ext z
  rcases z with ⟨x, y⟩
  rw [Submodule.mem_adjoint_iff]
  change (∀ a b, (a, b) ∈ A.graph →
    inner ℂ b x - inner ℂ a y = 0) ↔ (x, y) ∈ A.graph
  rw [shiftedInverse_graph_iff]
  constructor
  · intro h
    apply ext_inner_left ℂ
    intro f
    have hg : (R f, f - (c : ℂ) • R f) ∈ A.graph := by
      apply (shiftedInverse_graph_iff R hi c _ _).2
      rw [sub_add_cancel]
    have he := h _ _ hg
    have he' : inner ℂ f x - (c : ℂ) * inner ℂ (R f) x = inner ℂ (R f) y := by
      simpa only [inner_sub_left, inner_smul_left, hc, sub_eq_zero] using he
    calc
      inner ℂ f (R (y + (c : ℂ) • x)) = inner ℂ (R f) (y + (c : ℂ) • x) :=
        (hs f _).symm
      _ = inner ℂ (R f) y + (c : ℂ) * inner ℂ (R f) x := by
        rw [inner_add_right, inner_smul_right]
      _ = inner ℂ f x := eq_sub_iff_add_eq.mp he'.symm
  · intro h a b hab
    have hab' := (shiftedInverse_graph_iff R hi c a b).1 hab
    have hs' : inner ℂ (R (b + (c : ℂ) • a)) (y + (c : ℂ) • x) =
        inner ℂ (b + (c : ℂ) • a) (R (y + (c : ℂ) • x)) := hs _ _
    rw [hab', h] at hs'
    simp only [inner_add_right, inner_add_left, inner_smul_left, inner_smul_right, hc] at hs'
    exact sub_eq_zero.mpr (add_right_cancel hs').symm

end Inverse

open SFLean.Full.Operators

section Forms

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

omit [CompleteSpace H] in
theorem shiftedInverse_graph_subset_weakGraph (D : Set (FormJet H ι))
    (b : FormJet H ι → FormJet H ι → ℂ) (c : ℝ)
    (R : physicalSpace D →L[ℂ] physicalSpace D) (hi : Function.Injective R)
    (hR : IsWeakResolvent D b c R) :
    ((shiftedInverse R hi c).graph : Set _) ⊆ weakGraph D b := by
  intro z hz
  have hz' := (shiftedInverse_graph_iff R hi c z.1 z.2).1 hz
  obtain ⟨C, hC, hsolve⟩ := hR
  obtain ⟨u, hu, hsu, _, heq⟩ := hsolve (z.2 + (c : ℂ) • z.1)
  have hsu' : scalar u = (z.1 : H) := hsu.trans (congrArg Subtype.val hz')
  refine ⟨u, hu, hsu', ?_⟩
  intro v hv
  have he := heq v hv
  change b v u + (c : ℂ) * inner ℂ (scalar v) (scalar u) =
    inner ℂ (scalar v) ((z.2 : H) + (c : ℂ) • (z.1 : H)) at he
  rw [hsu', inner_add_right, inner_smul_right] at he
  exact add_right_cancel he

omit [CompleteSpace H] [Fintype ι] in
theorem weakGraph_symmetric (D : Set (FormJet H ι))
    (q : FormJet H ι → ℝ) (b : FormJet H ι → FormJet H ι → ℂ)
    (hb : FormPairLaws D b q) {x y : physicalSpace D × physicalSpace D}
    (hx : x ∈ weakGraph D b) (hy : y ∈ weakGraph D b) :
    inner ℂ x.2 y.1 = inner ℂ x.1 y.2 := by
  obtain ⟨u, hu, hsu, heu⟩ := hx
  obtain ⟨v, hv, hsv, hev⟩ := hy
  have h := hb.2.1 u hu v hv
  rw [hev u hu, heu v hv, hsu, hsv] at h
  change inner ℂ (x.2 : H) (y.1 : H) = inner ℂ (x.1 : H) (y.2 : H)
  exact (inner_conj_symm (𝕜 := ℂ) (x.2 : H) (y.1 : H)).symm.trans h.symm

theorem WeakResolventInverseStatement_holds :
    SFLean.Full.Operators.WeakResolventInverseStatement (H := H) (ι := ι) := by
  intro D q b c R _ hb hR hs hi hd
  let A := shiftedInverse R hi c
  have hA : IsSelfAdjoint A := shiftedInverse_isSelfAdjoint R hi c hs hd
  have hsub : (A.graph : Set _) ⊆ weakGraph D b :=
    shiftedInverse_graph_subset_weakGraph D b c R hi hR
  refine ⟨A, hA, Set.Subset.antisymm hsub ?_⟩
  intro z hz
  have hz' : z ∈ A.graph.adjoint := by
    rw [Submodule.mem_adjoint_iff]
    intro a v hav
    exact sub_eq_zero.mpr (weakGraph_symmetric D q b hb (hsub hav) hz)
  have hstar : A.adjoint = A := hA
  rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hA.dense_domain, hstar] at hz'
  exact hz'

end Forms

end SFLean.Full.Operators.Fix.Reuse.OPW059
