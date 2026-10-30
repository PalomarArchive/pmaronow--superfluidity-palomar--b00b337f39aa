module

public import SFLean.W.RESID325.Symmetry
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval
public import SFLean.Full.Contrib.RESID221.HalfRows

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID325
open SFLean.Full.Thermal.Energy

/-- The spectral coefficient vanishes between distinct labelled energies. -/
theorem labelled_cross_zero {g : Geometry} {r a e : ℝ} {j : ℕ}
    {W : Point → ℝ} {u v : Jet g j}
    (hu : u ∈ formDomain g r j univ false)
    (he : ∀ w ∈ formDomain g r j univ false,
      formPair W w u = (e : ℂ) * inner ℂ w.1 u.1)
    (hW : boundedField W) (hv : weakEigenvector g r j W a v) (hea : e ≠ a) :
    inner ℂ u.1 v.1 = 0 := by
  have h := weakEigenvector_labelled hW hv u hu
  have h' := he v (bosonicDomain_subset_labelled g r j univ hv.1)
  rw [THX001.formPair_star, h', star_mul, Complex.star_def,
    Complex.conj_ofReal, ← inner_conj_symm] at h
  simp only [starRingEnd_self_apply] at h
  have hz : ((e : ℂ) - (a : ℂ)) * inner ℂ u.1 v.1 = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hea))

/-- Completeness makes the supplied heat pairing act at the exact eigenvalue. -/
theorem spectral_pairing_eigenvector {g : Geometry} {r a t : ℝ} {j : ℕ}
    {W : Point → ℝ} (hW : boundedField W) {v : Jet g j}
    (hv : weakEigenvector g r j W a v)
    (E : ℕ → ℝ) (w : ℕ → Jet g j)
    (ho : Orthonormal ℂ (fun k => (w k).1))
    (hc : closure (Submodule.span ℂ (range (fun k => (w k).1)) : Set (Scalar g j)) =
      scalarCarrier g r j false)
    (he : ∀ k, w k ∈ formDomain g r j univ false ∧
      ∀ u ∈ formDomain g r j univ false,
        formPair W u (w k) = (E k : ℂ) * inner ℂ u.1 (w k).1)
    (u : Scalar g j) :
    (∑' k, (Real.exp (-t * E k) : ℂ) * inner ℂ u (w k).1 * inner ℂ (w k).1 v.1) =
      inner ℂ u ((Real.exp (-t * a) : ℂ) • v.1) := by
  let S := (Submodule.span ℂ (range (fun k => (w k).1))).topologicalClosure
  let : IsClosed (S : Set (Scalar g j)) := Submodule.isClosed_topologicalClosure _
  obtain ⟨b, hb⟩ := Contrib.CC01.HalfTrace.carrier_basis S _ ho rfl
  have hvm : v.1 ∈ S := by
    change v.1 ∈ closure (Submodule.span ℂ (range (fun k => (w k).1)) : Set (Scalar g j))
    rw [hc]
    exact subset_closure ⟨v, bosonicDomain_subset_labelled g r j univ hv.1, rfl⟩
  have hs : HasSum (fun k => inner ℂ u (w k).1 * inner ℂ (w k).1 v.1)
      (inner ℂ u v.1) := by
    have h := (b.hasSum_repr ⟨v.1, hvm⟩).mapL ((innerSL ℂ u).comp S.subtypeL)
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      HilbertBasis.repr_apply_apply, Submodule.subtypeL_apply, Submodule.coe_inner,
      Submodule.coe_smul, inner_smul_right,
      hb, mul_comm] using h
  calc
    _ = ∑' k, (Real.exp (-t * a) : ℂ) *
        (inner ℂ u (w k).1 * inner ℂ (w k).1 v.1) := by
      apply tsum_congr
      intro k
      by_cases hk : E k = a
      · rw [hk, mul_assoc]
      · rw [labelled_cross_zero (he k).1 (he k).2 hW hv hk]
        simp
    _ = (Real.exp (-t * a) : ℂ) * inner ℂ u v.1 := (hs.mul_left _).tsum_eq
    _ = _ := (inner_smul_right _ _ _).symm

end SFLean.Full.W.RESID325
