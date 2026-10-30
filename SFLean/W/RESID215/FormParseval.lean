module

public import SFLean.W.THX001.SpectralLower
public import SFLean.W.THW020.Hilbert
public import SFLean.W.THX005.FormEnergy
public import SFLean.W.ACAL43.Reference

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.RESID215
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

theorem zero_formPair {g : Geometry} {j : ℕ} (u v : Jet g j) :
    formPair (fun _ => 0) u v = ∑ p : Direction j, inner ℂ (u.2 p) (v.2 p) := by
  simp [formPair, particleSum]

theorem zero_fieldEnergy {g : Geometry} {j : ℕ} (u : Jet g j) :
    fieldEnergy (fun _ => 0) u = kinetic u := by
  simp [fieldEnergy, potential, particleSum]

theorem lift_inner_right {g : Geometry} {r : ℝ} {j : ℕ} {e : ℝ} {v : Jet g j}
    (he : weakEigenvector g r j (fun _ => 0) e v) (u : hilbertForm g r j) :
    inner ℂ u (liftJet v he.1) =
      ((1 + e : ℝ) : ℂ) * inner ℂ (scalarMap g r j u) v.1 := by
  change inner ℂ (u : HilbertJet g j) (liftJet v he.1 : HilbertJet g j) = _
  rw [jet_inner, jetEquiv_liftJet]
  have hh := he.2 (jetEquiv g j u) u.property
  rw [zero_formPair] at hh
  rw [hh, scalarMap_apply]
  push_cast
  ring

theorem kinetic_spectral_hasSum {g : Geometry} {r : ℝ} {j : ℕ}
    {v : ℕ → Jet g j} {e : ℕ → ℝ}
    (hv : Orthonormal ℂ (fun k => (v k).1))
    (he : ∀ k, weakEigenvector g r j (fun _ => 0) (e k) (v k))
    (hc : closure (Submodule.span ℂ (range (fun k => (v k).1))) =
      scalarCarrier g r j true)
    (u : Jet g j) (hu : u ∈ formDomain g r j univ true) :
    HasSum (fun k => e k * ‖inner ℂ (v k).1 u.1‖ ^ 2) (kinetic u) := by
  classical
  let : IsClosed (hilbertForm g r j : Set (HilbertJet g j)) := hilbertForm_closed g r j
  let : CompleteSpace (hilbertForm g r j) := IsClosed.completeSpace_coe
  have he0 (k : ℕ) : 0 ≤ e k := by
    rw [SFLean.Full.W.THX005.eigenvalue_eq_fieldEnergy (he k) (hv.norm_eq_one k),
      zero_fieldEnergy]
    exact kinetic_nonneg _
  let c : ℕ → ℝ := fun k => Real.sqrt (1 + e k)
  have hcpos (k : ℕ) : 0 < c k := Real.sqrt_pos.mpr (by linarith [he0 k])
  have hcsq (k : ℕ) : c k ^ 2 = 1 + e k := Real.sq_sqrt (by linarith [he0 k])
  let w : ℕ → hilbertForm g r j := fun k => ((c k)⁻¹ : ℂ) • liftJet (v k) (he k).1
  have hinner (x : hilbertForm g r j) (k : ℕ) :
      inner ℂ x (w k) = (c k : ℂ) * inner ℂ (scalarMap g r j x) (v k).1 := by
    rw [show w k = ((c k)⁻¹ : ℂ) • liftJet (v k) (he k).1 from rfl,
      inner_smul_right, lift_inner_right (he k)]
    have heq : ((c k)⁻¹ : ℂ) * ((1 + e k : ℝ) : ℂ) = (c k : ℂ) := by
      rw [← hcsq]
      push_cast
      field_simp [(hcpos k).ne']
    rw [← mul_assoc, heq]
  have hscalar (k : ℕ) : scalarMap g r j (w k) = ((c k)⁻¹ : ℂ) • (v k).1 := by
    rw [show w k = ((c k)⁻¹ : ℂ) • liftJet (v k) (he k).1 from rfl, map_smul,
      scalarMap_apply, jetEquiv_liftJet]
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro k l
    rw [hinner, hscalar, inner_smul_left, map_inv₀, Complex.conj_ofReal,
      orthonormal_iff_ite.mp hv]
    by_cases hkl : k = l
    · subst l
      simp [(hcpos k).ne']
    · simp [hkl]
  have htotal : (Submodule.span ℂ (range w))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hxw (k : ℕ) : inner ℂ x (w k) = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hx (w k)
        (Submodule.subset_span ⟨k, rfl⟩)
    have hxv (k : ℕ) : inner ℂ (scalarMap g r j x) (v k).1 = 0 := by
      have hh := hxw k
      rw [hinner] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (hcpos k).ne')
    have hspan : Submodule.span ℂ (range (fun k => (v k).1)) ≤
        (innerSL ℂ (scalarMap g r j x)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact hxv k
    have hcl := Submodule.topologicalClosure_minimal _ hspan
      (innerSL ℂ (scalarMap g r j x)).isClosed_ker
    have hmem : scalarMap g r j x ∈
        (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure := by
      change scalarMap g r j x ∈ closure (Submodule.span ℂ (range (fun k => (v k).1)) :
        Set (Scalar g j))
      rw [hc]
      exact subset_closure ⟨jetEquiv g j x, x.property, rfl⟩
    have hx0 : scalarMap g r j x = 0 := inner_self_eq_zero.mp (hcl hmem)
    have hjet : jetEquiv g j (x : HilbertJet g j) = 0 :=
      SFLean.Full.W.THX001.form_scalar_injOn g r j univ true x.property
        (formSubmodule g r j).zero_mem hx0
    apply Subtype.ext
    exact (jetEquiv g j).injective (by simpa using hjet)
  let b := HilbertBasis.mkOfOrthogonalEqBot hw htotal
  have hb (k : ℕ) : b k = w k := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hw htotal) k
  have hcoeff (k : ℕ) : ‖inner ℂ (b k) (liftJet u hu)‖ ^ 2 =
      (1 + e k) * ‖inner ℂ (v k).1 u.1‖ ^ 2 := by
    rw [hb, norm_inner_symm (w k) (liftJet u hu), hinner, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hcpos k), mul_pow, hcsq,
      scalarMap_apply, jetEquiv_liftJet, norm_inner_symm]
  have hp := OAI.HardSphere.Density.parseval b (liftJet u hu)
  have hn : ‖liftJet u hu‖ ^ 2 = ‖u.1‖ ^ 2 + kinetic u := by
    change ‖(liftJet u hu : HilbertJet g j)‖ ^ 2 = _
    rw [SFLean.Full.W.THW020.hilbertJet_norm_sq]
    rfl
  rw [hn] at hp
  simp_rw [hcoeff] at hp
  have hscalar_mem : u.1 ∈
      (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure := by
    change u.1 ∈ closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j))
    rw [hc]
    exact subset_closure ⟨u, hu, rfl⟩
  have hm := SFLean.Full.W.OPW064.parseval_on_closure _ hv u.1 hscalar_mem
  convert hp.sub hm using 1
  · funext k
    ring
  · ring

end SFLean.Full.W.RESID215
