module

public import SFLean.W.THW018.CarrierDensity
public import SFLean.W.THX004.Representation
public import SFLean.W.THX001.FormBounds
public import SFLean.W.CRM03.CompactBasis
public import SFLean.Full.Operators.Fix.Reuse.OPW063.ResolventEigenfamily

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace SFLean.Full.W.CRM03
open SFLean.Full.Thermal.Energy

abbrev carrier (g : Geometry) (r : ℝ) (j : ℕ) : Submodule ℂ (Scalar g j) :=
  THW018.carrierSubmodule g r j true

theorem scalar_mem_carrier {g : Geometry} {r : ℝ} {j : ℕ}
    {u : Jet g j} (hu : u ∈ formDomain g r j univ true) : u.1 ∈ carrier g r j := by
  rw [THW018.mem_carrierSubmodule]
  exact subset_closure ⟨u, hu, rfl⟩

theorem resolvent_on_carrier (g : Geometry) (hg : geometryValid g) (r : ℝ) (j : ℕ)
    (W : Point → ℝ) (hW : boundedField W) (M : ℝ) (hM : ∀ x, W x ≤ M)
    (hM0 : 0 ≤ M) :
    ∃ R : carrier g r j →L[ℂ] carrier g r j,
      R.IsPositive ∧ IsCompactOperator R ∧ Function.Injective R ∧
      ∀ f : carrier g r j, ∃ u ∈ formDomain g r j univ true,
        u.1 = (R f : Scalar g j) ∧ ∀ v ∈ formDomain g r j univ true,
          formPair W v u + ((1 + (j : ℝ) * M : ℝ) : ℂ) * inner ℂ v.1 u.1 =
            inner ℂ v.1 (f : Scalar g j) := by
  obtain ⟨R, hpos, hcompact, hsolve⟩ :=
    THX004.ResolventRepresentationStatement_holds g hg r j W M hW hM hM0
  have hmem (f : Scalar g j) : R f ∈ carrier g r j := by
    obtain ⟨u, hu, hs, -⟩ := hsolve f
    exact hs ▸ scalar_mem_carrier hu
  let S : carrier g r j →L[ℂ] carrier g r j :=
    (R.codRestrict (carrier g r j) hmem).comp (carrier g r j).subtypeL
  have hc : IsClosed (carrier g r j : Set (Scalar g j)) :=
    Submodule.isClosed_topologicalClosure _
  refine ⟨S, ?_, (hcompact.codRestrict hmem hc).comp_clm _, ?_, ?_⟩
  · apply (ContinuousLinearMap.isPositive_iff S).mpr
    exact ⟨fun x y => hpos.isSymmetric x.val y.val,
      fun x => hpos.inner_nonneg_left x.val⟩
  · apply (injective_iff_map_eq_zero S).mpr
    intro f hf
    obtain ⟨u, hu, hs, he⟩ := hsolve f.val
    have hs0 : u.1 = 0 := by
      rw [hs]
      exact congrArg Subtype.val hf
    have hu0 : u = 0 := THX001.form_scalar_injOn g r j univ true hu
      (THW005.domainSubmodule g r j univ true).zero_mem hs0
    have hzero (v : Scalar g j) (hv : v ∈ Prod.fst '' formDomain g r j univ true) :
        inner ℂ v f.val = 0 := by
      obtain ⟨v, hv, rfl⟩ := hv
      simpa [hu0, THW005.formPair_zero_right] using (he v hv).symm
    have hff : inner ℂ f.val f.val = 0 := by
      apply closure_minimal hzero
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
      exact (THW018.mem_carrierSubmodule g r j true f.val).mp f.property
    exact Subtype.ext ((inner_self_eq_zero (𝕜 := ℂ)).mp hff)
  · intro f
    exact hsolve f.val

theorem weak_basis_at (g : Geometry) (hg : geometryValid g) (r : ℝ) (j : ℕ)
    (hH : ¬ FiniteDimensional ℂ (carrier g r j)) (W : Point → ℝ) (hW : boundedField W) :
    ∃ (a : ℕ → ℝ) (v : ℕ → Jet g j),
      Monotone a ∧ Tendsto a atTop atTop ∧
      Orthonormal ℂ (fun k => (v k).1) ∧
      closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j)) =
        scalarCarrier g r j true ∧
      ∀ k, weakEigenvector g r j W (a k) (v k) := by
  classical
  let : IsClosed (carrier g r j : Set (Scalar g j)) :=
    Submodule.isClosed_topologicalClosure _
  let : CompleteSpace (carrier g r j) := IsClosed.completeSpace_coe
  obtain ⟨M, hM0, hM⟩ := hW.2
  obtain ⟨R, hR, hc, hi, hsolve⟩ := resolvent_on_carrier g hg r j W hW M
    (fun x => (hM x).2) hM0
  obtain ⟨b, w, hp, ha, ht, he⟩ := ordered_compact_basis hH R hR hc hi
  choose u hu hs hweak using fun k : ℕ => hsolve (b k)
  let v : ℕ → Jet g j := fun k => (w k : ℂ)⁻¹ • u k
  have hw (k : ℕ) : (w k : ℂ) ≠ 0 := by exact_mod_cast (hp k).ne'
  have hus (k : ℕ) : (u k).1 = (w k : ℂ) • (b k : Scalar g j) := by
    rw [hs, he]
    rfl
  have hvs (k : ℕ) : (v k).1 = (b k : Scalar g j) := by
    dsimp only [v]
    rw [Prod.smul_fst, hus, smul_smul, inv_mul_cancel₀ (hw k), one_smul]
  have hvD (k : ℕ) : v k ∈ formDomain g r j univ true :=
    (THW005.domainSubmodule g r j univ true).smul_mem _ (hu k)
  refine ⟨fun k => (w k)⁻¹ - (1 + (j : ℝ) * M), v, ?_, ?_, ?_, ?_, ?_⟩
  · intro k l hkl
    exact sub_le_sub_right ((inv_le_inv₀ (hp k) (hp l)).mpr (ha hkl)) _
  · have hgt : Tendsto w atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hp⟩
    simpa only [sub_eq_add_neg, Pi.inv_apply] using
      tendsto_atTop_add_const_right atTop (-(1 + (j : ℝ) * M))
        hgt.inv_tendsto_nhdsGT_zero
  · simpa only [Function.comp_def, Submodule.coe_subtypeₗᵢ,
      Submodule.coe_subtype, hvs] using
        b.orthonormal.comp_linearIsometry (carrier g r j).subtypeₗᵢ
  · have hd : Dense ((Submodule.span ℂ (range b)) : Set (carrier g r j)) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
    have hc := SFLean.Full.Operators.Fix.Reuse.OPW063.closedSpan_coe_eq_of_dense
      (carrier g r j) (Submodule.isClosed_topologicalClosure _) b hd
    simp only [hvs]
    exact (congrArg (fun K : Submodule ℂ (Scalar g j) => (K : Set (Scalar g j))) hc).trans
      (Set.ext fun f => THW018.mem_carrierSubmodule g r j true f)
  · intro k
    refine ⟨hvD k, ?_⟩
    intro z hz
    change formPair W z ((w k : ℂ)⁻¹ • u k) = _
    rw [THW005.formPair_smul_right, hvs, Complex.ofReal_sub, Complex.ofReal_inv]
    have heq := hweak k z hz
    rw [hus, inner_smul_right] at heq
    rw [eq_sub_of_add_eq heq]
    field_simp [hw k]

end SFLean.Full.W.CRM03
