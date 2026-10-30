module

public import SFLean.W.RESID328.Projection
public import SFLean.W.RESID328.Pairing
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID328
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID222

theorem carrier_inner_expansion {g : Geometry} {r : ℝ} {j : ℕ}
    {v : ℕ → Jet g j} (hon : Orthonormal ℂ (fun k => (v k).1))
    (hc : closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j)) =
      scalarCarrier g r j false) (u f : Scalar g j)
    (hf : f ∈ scalarCarrier g r j false) :
    (∑' k, inner ℂ u (v k).1 * inner ℂ (v k).1 f) = inner ℂ u f := by
  let S := THW018.carrierSubmodule g r j false
  let _ : IsClosed (S : Set (Scalar g j)) := isClosed_closure
  let _ : CompleteSpace S := IsClosed.completeSpace_coe
  have hS : (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure = S := by
    apply SetLike.coe_injective
    exact hc.trans (by rw [THW018.scalarCarrier_eq_smooth_closure]; rfl)
  obtain ⟨e, he⟩ := SFLean.Full.Contrib.CC01.HalfTrace.carrier_basis S _ hon hS
  let z : S := ⟨f, (THW018.mem_carrierSubmodule _ _ _ _ _).mpr hf⟩
  have hs := ((e.hasSum_repr z).mapL S.subtypeL).mapL (innerSL ℂ u)
  have ht : HasSum (fun k => inner ℂ u (v k).1 * inner ℂ (v k).1 f)
      (inner ℂ u f) := by
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul,
      HilbertBasis.repr_apply_apply, inner_smul_right, Submodule.coe_inner,
      Submodule.subtypeL_apply, he, z, Submodule.coe_mk, smul_eq_mul, mul_comm] using hs
  exact ht.tsum_eq

theorem weak_eigenvectors_orthogonal {g : Geometry} {r : ℝ} {j : ℕ}
    {W : Point → ℝ} {a b : ℝ} {v w : Jet g j}
    (hv : v ∈ formDomain g r j univ false)
    (hw : w ∈ formDomain g r j univ false)
    (hev : ∀ u ∈ formDomain g r j univ false,
      formPair W u v = (a : ℂ) * inner ℂ u.1 v.1)
    (hew : ∀ u ∈ formDomain g r j univ false,
      formPair W u w = (b : ℂ) * inner ℂ u.1 w.1)
    (hab : a ≠ b) : inner ℂ v.1 w.1 = 0 := by
  have he : (a : ℂ) * inner ℂ v.1 w.1 = (b : ℂ) * inner ℂ v.1 w.1 := by
    calc
      _ = star (formPair W w v) := by
        rw [hev _ hw, star_mul]
        change (a : ℂ) * inner ℂ v.1 w.1 =
          (starRingEnd ℂ) (inner ℂ w.1 v.1) * (starRingEnd ℂ) (a : ℂ)
        rw [inner_conj_symm, Complex.conj_ofReal, mul_comm]
      _ = _ := by rw [← THX001.formPair_star, hew _ hv]
  exact (mul_eq_mul_right_iff.mp he).resolve_left (by exact_mod_cast hab)

theorem weak_heat_series {g : Geometry} {r t : ℝ} {j : ℕ}
    {W : Point → ℝ} {E : ℕ → ℝ} {v : ℕ → Jet g j}
    (hon : Orthonormal ℂ (fun k => (v k).1))
    (hc : closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j)) =
      scalarCarrier g r j false)
    (hev : ∀ k, v k ∈ formDomain g r j univ false ∧
      ∀ u ∈ formDomain g r j univ false,
        formPair W u (v k) = (E k : ℂ) * inner ℂ u.1 (v k).1)
    {a : ℝ} {w : Jet g j} (hw : w ∈ formDomain g r j univ false)
    (hew : ∀ u ∈ formDomain g r j univ false,
      formPair W u w = (a : ℂ) * inner ℂ u.1 w.1)
    (u : Scalar g j) :
    (∑' k, (Real.exp (-t * E k) : ℂ) * inner ℂ u (v k).1 * inner ℂ (v k).1 w.1) =
      inner ℂ u ((Real.exp (-t * a) : ℂ) • w.1) := by
  have ht (k : ℕ) :
      (Real.exp (-t * E k) : ℂ) * inner ℂ u (v k).1 * inner ℂ (v k).1 w.1 =
        (Real.exp (-t * a) : ℂ) * (inner ℂ u (v k).1 * inner ℂ (v k).1 w.1) := by
    by_cases ha : E k = a
    · rw [ha, mul_assoc]
    · rw [weak_eigenvectors_orthogonal (hev k).1 hw (hev k).2 hew ha,
        mul_zero, mul_zero, mul_zero]
  simp_rw [ht]
  rw [tsum_mul_left, carrier_inner_expansion hon hc u w.1 (subset_closure ⟨w, hw, rfl⟩),
    inner_smul_right]

theorem labelled_row_weak_action {g : Geometry} {h : HeatKernelData g}
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h)
    {r t : ℝ} {j : ℕ} {W : Point → ℝ} (hr : 0 < r) (hj : 0 < j)
    (ht : 0 < t) (hW : boundedField W) (R : Config j → Scalar g j)
    (hR : ∀ᵐ X ∂configLaw g j, (R X : Config j → ℂ) =ᵐ[configLaw g j]
      fun Y => (h.labelled r j W t X Y : ℂ))
    {a : ℝ} {w : Jet g j} (hw : w ∈ formDomain g r j univ false)
    (hn : ‖w.1‖ = 1)
    (hew : ∀ u ∈ formDomain g r j univ false,
      formPair W u w = (a : ℂ) * inner ℂ u.1 w.1) :
    ∀ᵐ X ∂configLaw g j, inner ℂ (R X) w.1 =
      (Real.exp (-t * a) : ℂ) * w.1 X := by
  let _ := THW079.configLaw_sigmaFinite g j
  obtain ⟨E, v, _, _, hon, hc, _, hev, hpair⟩ :=
    (hres.2 r j W hr hj hW).2.2 ⟨w, hw, hn⟩
  apply row_coefficient_of_pairing (fun X Y => (h.labelled r j W t X Y : ℂ)) R hR
    (fun X Y => by simp) w.1 (Real.exp (-t * a))
  · exact fun u => (hpair t ht u w.1).1
  · intro u
    exact (hpair t ht u w.1).2.2.trans (weak_heat_series hon hc hev hw hew u)

end SFLean.Full.W.RESID328
