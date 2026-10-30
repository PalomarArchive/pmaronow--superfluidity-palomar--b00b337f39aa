module

public import SFLean.Full.Contrib.CRM.Spectral
public import SFLean.W.ARM12.Expansion

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology BigOperators

namespace SFLean.Full.W.CRM13

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CRM
open SFLean.Full.W.THW007

theorem distinguished_eigenvalue_nonneg {p : Parameters}
    {n : ℕ} {E : ℕ → ℝ} {v : ℕ → Jet p.geometry (n+1)}
    (hb : DistinguishedBasis p n E v) (k : ℕ) : 0 ≤ E k := by
  have h := (hb.2.2.2.2 k).2 (v k) (hb.2.2.2.2 k).1
  have hn := hb.2.2.1.norm_eq_one k
  rw [SFLean.Full.W.THW005.formPair_self, inner_self_eq_norm_sq_to_K, hn] at h
  have hE : fieldEnergy (fun _ => 0) (v k) = E k := by
    apply Complex.ofReal_injective
    simpa only [one_pow, RCLike.ofReal_one, mul_one] using h
  rw [← hE, ARM12.fieldEnergy_zero]
  exact kinetic_nonneg _

theorem distinguished_graph_pair {p : Parameters}
    {n : ℕ} {E : ℕ → ℝ} {v : ℕ → Jet p.geometry (n+1)}
    (hb : DistinguishedBasis p n E v) (k : ℕ)
    (u : Jet p.geometry (n+1))
    (hu : u ∈ distinguishedDomain p.geometry (radius p) n) :
    inner ℂ ((jetEquiv _ _).symm (v k)) ((jetEquiv _ _).symm u) =
      ((1 + E k : ℝ) : ℂ) * inner ℂ (v k).1 u.1 := by
  have hp : formPair (fun _ => 0) (v k) u =
      (E k : ℂ) * inner ℂ (v k).1 u.1 := by
    rw [SFLean.Full.W.THX001.formPair_star, (hb.2.2.2.2 k).2 u hu]
    simp only [map_mul, Complex.star_def, Complex.conj_ofReal, inner_conj_symm]
  rw [jet_inner, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, ← ARM12.formPair_zero, hp]
  push_cast
  ring

/-- The form-energy series also converges for vectors of arbitrary norm. -/
theorem distinguished_energy_hasSum {p : Parameters}
    {n : ℕ} {E : ℕ → ℝ} {v : ℕ → Jet p.geometry (n+1)}
    (hb : DistinguishedBasis p n E v)
    (u : Jet p.geometry (n+1))
    (hu : u ∈ distinguishedDomain p.geometry (radius p) n) :
    HasSum (fun k => E k * ‖inner ℂ (v k).1 u.1‖ ^ 2)
      (fieldEnergy (fun _ => 0) u) := by
  let g := p.geometry
  let r := radius p
  let j := n + 1
  let D := (SFLean.Full.W.THW005.domainSubmodule g r j univ false).comap
    (jetEquiv g j).toLinearMap
  let P : HilbertJet g j →L[ℂ] Scalar g j :=
    PiLp.proj 2 (fun _ : Option (Direction j) => Scalar g j) none
  have hD : IsClosed (D : Set (HilbertJet g j)) :=
    (formDomain_closed g r j univ false).preimage (jetEquiv g j).continuous
  have hP : Set.InjOn P D := by
    intro z hz w hw he
    apply (jetEquiv g j).injective
    exact SFLean.Full.W.THX001.form_scalar_injOn g r j univ false hz hw he
  have hp (t : Jet g j) : P ((jetEquiv g j).symm t) = t.1 := by
    change (jetEquiv g j ((jetEquiv g j).symm t)).1 = t.1
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hmem (t : Jet g j) (ht : t ∈ distinguishedDomain g r n) :
      (jetEquiv g j).symm t ∈ D := by
    change jetEquiv g j ((jetEquiv g j).symm t) ∈ formDomain g r j univ false
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ht.1
  have hc : u.1 ∈ (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure := by
    change u.1 ∈ closure (Submodule.span ℂ (range (fun k => (v k).1)) :
      Set (Scalar g j))
    rw [hb.2.2.2.1]
    exact subset_closure ⟨u, hu, rfl⟩
  have hmass := SFLean.Full.Operators.Fix.Reuse.OPW064.parseval_on_closure
    (fun k => (v k).1) hb.2.2.1 u.1 hc
  have hs := ARM12.graph_parseval D hD P hP
    (fun k => (jetEquiv g j).symm (v k))
    (fun k => hmem (v k) (hb.2.2.2.2 k).1)
    (fun k => 1 + E k) (fun k => by linarith [distinguished_eigenvalue_nonneg hb k])
    (by simpa only [hp] using hb.2.2.1)
    ((jetEquiv g j).symm u) (hmem u hu) (by simpa only [hp] using hc)
    (fun k l => distinguished_graph_pair hb k (v l) (hb.2.2.2.2 l).1)
    (fun k => distinguished_graph_pair hb k u hu)
  simp only [hp, ARM12.graph_norm_sq] at hs
  convert hs.sub hmass using 1
  · funext k
    ring
  · rw [ARM12.fieldEnergy_zero]
    ring

theorem DistinguishedExpansionStatement_holds :
    SFLean.Full.Contrib.CRM.DistinguishedExpansionStatement := by
  intro p _hp n E v hb u hu hn
  have hc : u.1 ∈ (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure := by
    change u.1 ∈ closure (Submodule.span ℂ (range (fun k => (v k).1)) :
      Set (Scalar p.geometry (n+1)))
    rw [hb.2.2.2.1]
    exact subset_closure ⟨u, hu, rfl⟩
  have hm := SFLean.Full.Operators.Fix.Reuse.OPW064.parseval_on_closure
    (fun k => (v k).1) hb.2.2.1 u.1 hc
  have he := distinguished_energy_hasSum hb u hu
  exact ⟨by simpa only [hn, one_pow] using hm, he.summable, he.tsum_eq⟩

end SFLean.Full.W.CRM13
