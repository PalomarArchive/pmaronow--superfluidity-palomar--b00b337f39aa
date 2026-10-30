module

public import SFLean.W.ARM12.Expansion
public import SFLean.W.THX005.SpectralEntropy

@[expose] public section

noncomputable section
open Set
open scoped Topology BigOperators

namespace SFLean.Full.W.RESID217
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

theorem eigenvalue_nonneg {g : Geometry} {r : ℝ} {j : ℕ}
    {v : ℕ → Jet g j} {e : ℕ → ℝ}
    (hv : Orthonormal ℂ (fun k => (v k).1))
    (he : ∀ k, weakEigenvector g r j (fun _ => 0) (e k) (v k)) (k : ℕ) :
    0 ≤ e k := by
  rw [THX005.eigenvalue_eq_fieldEnergy (he k) (hv.norm_eq_one k), ARM12.fieldEnergy_zero]
  exact kinetic_nonneg _

theorem eigen_graph_pair {g : Geometry} {r : ℝ} {j : ℕ}
    {v : ℕ → Jet g j} {e : ℕ → ℝ}
    (he : ∀ k, weakEigenvector g r j (fun _ => 0) (e k) (v k))
    (k : ℕ) (u : Jet g j) (hu : u ∈ formDomain g r j univ true) :
    inner ℂ ((jetEquiv g j).symm (v k)) ((jetEquiv g j).symm u) =
      ((1 + e k : ℝ) : ℂ) * inner ℂ (v k).1 u.1 := by
  have hp : formPair (fun _ => 0) (v k) u = (e k : ℂ) * inner ℂ (v k).1 u.1 := by
    rw [THX001.formPair_star, (he k).2 u hu]
    simp only [map_mul, Complex.star_def, Complex.conj_ofReal, inner_conj_symm]
  rw [jet_inner, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, ← ARM12.formPair_zero, hp]
  push_cast
  ring

theorem kinetic_expansion {g : Geometry} {r : ℝ} {j : ℕ}
    {v : ℕ → Jet g j} {e : ℕ → ℝ}
    (hv : Orthonormal ℂ (fun k => (v k).1))
    (he : ∀ k, weakEigenvector g r j (fun _ => 0) (e k) (v k))
    (hc : closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j)) =
      scalarCarrier g r j true)
    (u : Jet g j) (hu : u ∈ formDomain g r j univ true) :
    HasSum (fun k => e k * ‖inner ℂ (v k).1 u.1‖ ^ 2) (kinetic u) := by
  let D := hilbertForm g r j
  let P : HilbertJet g j →L[ℂ] Scalar g j :=
    PiLp.proj 2 (fun _ : Option (Direction j) => Scalar g j) none
  have hP : Set.InjOn P D := by
    intro z hz w hw hzw
    apply (jetEquiv g j).injective
    exact THX001.form_scalar_injOn g r j univ true hz hw hzw
  have hp (t : Jet g j) : P ((jetEquiv g j).symm t) = t.1 := by
    change (jetEquiv g j ((jetEquiv g j).symm t)).1 = t.1
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hmem (t : Jet g j) (ht : t ∈ formDomain g r j univ true) :
      (jetEquiv g j).symm t ∈ D := by
    change jetEquiv g j ((jetEquiv g j).symm t) ∈ formDomain g r j univ true
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  have hcu : u.1 ∈ (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure := by
    change u.1 ∈ closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j))
    rw [hc]
    exact subset_closure ⟨u, hu, rfl⟩
  have hm := SFLean.Full.Operators.Fix.Reuse.OPW064.parseval_on_closure
    (fun k => (v k).1) hv u.1 hcu
  have hs := ARM12.graph_parseval D (hilbertForm_closed g r j) P hP
    (fun k => (jetEquiv g j).symm (v k)) (fun k => hmem (v k) (he k).1)
    (fun k => 1 + e k) (fun k => by linarith [eigenvalue_nonneg hv he k])
    (by simpa only [hp] using hv) ((jetEquiv g j).symm u) (hmem u hu)
    (by simpa only [hp] using hcu)
    (fun k l => eigen_graph_pair he k (v l) (he l).1)
    (fun k => eigen_graph_pair he k u hu)
  simp only [hp, ARM12.graph_norm_sq] at hs
  convert hs.sub hm using 1
  · funext k; ring
  · ring

theorem state_kinetic_expansion {g : Geometry} {r : ℝ} {j : ℕ}
    {σ : State g j} (hσ : stateValid r univ σ) (hK : finiteKinetic σ)
    {v : ℕ → Jet g j} {e : ℕ → ℝ}
    (hv : Orthonormal ℂ (fun k => (v k).1))
    (he : ∀ k, weakEigenvector g r j (fun _ => 0) (e k) (v k))
    (hc : closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j)) =
      scalarCarrier g r j true) :
    HasSum (fun k => e k * THX005.spectralDiagonal σ v k) (stateKinetic σ) := by
  let f (z : {i : ℕ // 0 < σ.weight i} × ℕ) :=
    σ.weight z.1.val * (e z.2 * ‖inner ℂ (v z.2).1 (σ.vector z.1.val).1‖ ^ 2)
  have hrow (i : {i : ℕ // 0 < σ.weight i}) :
      HasSum (fun k => f (i,k)) (σ.weight i.val * kinetic (σ.vector i.val)) :=
    (kinetic_expansion hv he hc _ (hσ.2.2.1 i.val i.property).1).mul_left _
  have hsupp : Function.support (fun i => σ.weight i * kinetic (σ.vector i)) ⊆
      {i | 0 < σ.weight i} := by
    intro i hi
    exact lt_of_le_of_ne (hσ.1 i) (Ne.symm (fun hz => hi (by simp [hz])))
  have hsource : HasSum (fun i : {i : ℕ // 0 < σ.weight i} =>
      σ.weight i.val * kinetic (σ.vector i.val)) (stateKinetic σ) :=
    (hasSum_subtype_iff_of_support_subset hsupp).mpr hK.hasSum
  have hs : HasSum f (stateKinetic σ) :=
    SFLean.Full.Entropy.Vendor.QuantumTrace.StochasticOverlap.hasSum_prod_nonneg
      (fun z => mul_nonneg (hσ.1 _) (mul_nonneg (eigenvalue_nonneg hv he _) (sq_nonneg _)))
      hrow hsource
  have hs' : HasSum (fun z : ℕ × {i : ℕ // 0 < σ.weight i} => f (z.2,z.1))
      (stateKinetic σ) := (Equiv.prodComm _ _).hasSum_iff.mpr hs
  convert hs'.prod_fiberwise (fun k => (hs'.summable.prod_factor k).hasSum) using 1
  funext k
  simp only [THX005.spectralDiagonal, ← tsum_mul_left]
  apply tsum_congr
  intro i
  dsimp only [f]
  ring

end SFLean.Full.W.RESID217
