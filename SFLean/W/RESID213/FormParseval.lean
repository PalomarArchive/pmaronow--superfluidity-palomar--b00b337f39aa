module

public import SFLean.W.DEDUP17.KernelInvariance
public import SFLean.W.THX005.SpectralEntropy

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.RESID213
open SFLean.Full.Thermal.Energy

abbrev FormSpace (g : Geometry) (r : ℝ) (j : ℕ) :=
  DEDUP17.formSpace g r j univ

def liftJet {g : Geometry} {r : ℝ} {j : ℕ}
    (u : Jet g j) (hu : u ∈ formDomain g r j univ true) : FormSpace g r j :=
  ⟨(THW020.hilbertJetEquiv g j).symm u, by
    change THW020.hilbertJetEquiv g j ((THW020.hilbertJetEquiv g j).symm u) ∈
      formDomain g r j univ true
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hu⟩

theorem liftJet_scalar {g : Geometry} {r : ℝ} {j : ℕ}
    (u : Jet g j) (hu : u ∈ formDomain g r j univ true) :
    DEDUP17.formScalar g r j univ (liftJet u hu) = u.1 := by
  change (THW020.hilbertJetEquiv g j
    ((THW020.hilbertJetEquiv g j).symm u)).1 = u.1
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem liftJet_norm {g : Geometry} {r : ℝ} {j : ℕ}
    (u : Jet g j) (hu : u ∈ formDomain g r j univ true) :
    ‖liftJet u hu‖ ^ 2 = ‖u.1‖ ^ 2 + kinetic u := by
  change ‖(THW020.hilbertJetEquiv g j).symm u‖ ^ 2 = _
  rw [THW020.hilbertJet_norm_sq, ContinuousLinearEquiv.apply_symm_apply]

theorem form_inner_eigen {g : Geometry} {r : ℝ} {j : ℕ}
    {v : Jet g j} {e : ℝ} (he : weakEigenvector g r j (fun _ => 0) e v)
    (u : FormSpace g r j) :
    inner ℂ u (liftJet v he.1) =
      ((1 + e : ℝ) : ℂ) * inner ℂ (DEDUP17.formScalar g r j univ u) v.1 := by
  change inner ℂ (u : THW020.HilbertJet g j)
    ((THW020.hilbertJetEquiv g j).symm v) = _
  rw [THW020.hilbertJet_inner, ContinuousLinearEquiv.apply_symm_apply]
  have h := he.2 (THW020.hilbertJetEquiv g j u) u.property
  simp only [formPair, particleSum, Finset.sum_const_zero, Complex.ofReal_zero,
    zero_mul, integral_zero, sub_zero] at h
  rw [h]
  change inner ℂ (DEDUP17.formScalar g r j univ u) v.1 +
    (e : ℂ) * inner ℂ (DEDUP17.formScalar g r j univ u) v.1 = _
  push_cast
  ring

theorem eigen_energy_nonneg {g : Geometry} {r : ℝ} {j : ℕ}
    {v : ℕ → Jet g j} {e : ℕ → ℝ}
    (hv : Orthonormal ℂ (fun k => (v k).1))
    (he : ∀ k, weakEigenvector g r j (fun _ => 0) (e k) (v k)) (k : ℕ) :
    0 ≤ e k := by
  have h := THX005.eigenvalue_eq_fieldEnergy (he k) (hv.norm_eq_one k)
  simp only [fieldEnergy, potential, particleSum, Finset.sum_const_zero,
    zero_mul, integral_zero, sub_zero] at h
  rw [h]
  exact kinetic_nonneg (v k)

theorem spectral_form_hasSum {g : Geometry} {r : ℝ} {j : ℕ}
    {v : ℕ → Jet g j} {e : ℕ → ℝ}
    (hv : Orthonormal ℂ (fun k => (v k).1))
    (he : ∀ k, weakEigenvector g r j (fun _ => 0) (e k) (v k))
    (hc : closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j)) =
      scalarCarrier g r j true)
    (u : Jet g j) (hu : u ∈ formDomain g r j univ true) :
    HasSum (fun k => e k * ‖inner ℂ (v k).1 u.1‖ ^ 2) (kinetic u) := by
  classical
  let : IsClosed (FormSpace g r j : Set (THW020.HilbertJet g j)) :=
    DEDUP17.formSpace_closed g r j univ
  let : CompleteSpace (FormSpace g r j) := IsClosed.completeSpace_coe
  let c : ℕ → ℝ := fun k => Real.sqrt (1 + e k)
  have hcpos (k : ℕ) : 0 < c k := Real.sqrt_pos.mpr (by
    linarith [eigen_energy_nonneg hv he k])
  have hcsq (k : ℕ) : c k ^ 2 = 1 + e k :=
    Real.sq_sqrt (by linarith [eigen_energy_nonneg hv he k])
  let w : ℕ → FormSpace g r j := fun k => (c k : ℂ)⁻¹ • liftJet (v k) (he k).1
  have hwinner (x : FormSpace g r j) (k : ℕ) :
      inner ℂ x (w k) = (c k : ℂ) *
        inner ℂ (DEDUP17.formScalar g r j univ x) (v k).1 := by
    dsimp only [w]
    rw [inner_smul_right, form_inner_eigen (he k) x]
    have hsq : ((1 + e k : ℝ) : ℂ) = (c k : ℂ) ^ 2 := by
      exact_mod_cast (hcsq k).symm
    rw [hsq]
    field_simp
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i k
    rw [hwinner]
    dsimp only [w]
    rw [map_smul, liftJet_scalar, inner_smul_left]
    simp only [map_inv₀, Complex.conj_ofReal]
    rw [orthonormal_iff_ite.mp hv]
    split_ifs with hik
    · subst k
      have hz : (c i : ℂ) ≠ 0 := by exact_mod_cast (hcpos i).ne'
      field_simp
    · simp
  have hbot : (Submodule.span ℂ (range w))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have hzero (k : ℕ) :
        inner ℂ (DEDUP17.formScalar g r j univ x) (v k).1 = 0 := by
      have hh := (Submodule.mem_orthogonal' _ _).mp hx (w k)
        (Submodule.subset_span ⟨k, rfl⟩)
      rw [hwinner] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (hcpos k).ne')
    let K := (innerSL ℂ (DEDUP17.formScalar g r j univ x)).ker
    have hK : (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure ≤ K := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro _ ⟨k, rfl⟩
        exact hzero k
      · exact (innerSL ℂ (DEDUP17.formScalar g r j univ x)).isClosed_ker
    have hxmem : DEDUP17.formScalar g r j univ x ∈
        (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure := by
      change DEDUP17.formScalar g r j univ x ∈
        closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j))
      rw [hc]
      exact subset_closure ⟨THW020.hilbertJetEquiv g j x, x.property, rfl⟩
    have hxx : inner ℂ (DEDUP17.formScalar g r j univ x)
        (DEDUP17.formScalar g r j univ x) = 0 := hK hxmem
    have hxzero := inner_self_eq_zero.mp hxx
    change x = 0
    apply DEDUP17.formScalar_injective g r j univ
    simpa only [map_zero] using hxzero
  let b := HilbertBasis.mkOfOrthogonalEqBot hw hbot
  have hform := OAI.HardSphere.Density.parseval b (liftJet u hu)
  have hcoeff (k : ℕ) : ‖inner ℂ (b k) (liftJet u hu)‖ ^ 2 =
      (1 + e k) * ‖inner ℂ (v k).1 u.1‖ ^ 2 := by
    rw [show b k = w k from congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hw hbot) k,
      norm_inner_symm (w k) (liftJet u hu), hwinner, liftJet_scalar, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hcpos k), hcsq,
      norm_inner_symm]
  simp_rw [hcoeff] at hform
  rw [liftJet_norm] at hform
  have hscalar := THX005.orthonormal_parseval_on_closure hv (x := u.1) (by
    change u.1 ∈ closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set _)
    rw [hc]
    exact subset_closure ⟨u, hu, rfl⟩)
  convert hform.sub hscalar using 1
  · funext k
    ring
  · ring

end SFLean.Full.W.RESID213
