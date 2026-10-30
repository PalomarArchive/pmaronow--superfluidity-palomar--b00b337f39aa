module

public import SFLean.Full.Contrib.ARM.Dict
public import SFLean.W.ARM12.GraphParseval
public import SFLean.W.THW007.Core
public import SFLean.W.THX001.FormBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology BigOperators

namespace SFLean.Full.W.ARM12

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.ARM
open SFLean.Full.W.THW007

lemma fieldEnergy_zero {g : Geometry} {j : ℕ} (u : Jet g j) :
    fieldEnergy (fun _ => 0) u = kinetic u := by
  simp [fieldEnergy, potential, particleSum]

lemma formPair_zero {g : Geometry} {j : ℕ} (u w : Jet g j) :
    formPair (fun _ => 0) u w = ∑ p, inner ℂ (u.2 p) (w.2 p) := by
  simp [formPair, particleSum]

lemma graph_norm_sq {g : Geometry} {j : ℕ} (u : Jet g j) :
    ‖(jetEquiv g j).symm u‖ ^ 2 = ‖u.1‖ ^ 2 + kinetic u := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), jet_inner,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [map_add, map_sum]
  simp only [← norm_sq_eq_re_inner, kinetic]

theorem distinguished_eigenvalue_nonneg {q : SFLean.Full.Contrib.SUPT.Job}
    {n : ℕ} {E : ℕ → ℝ} {v : ℕ → Jet (energyParameters q).geometry (n+1)}
    (hb : DistinguishedBasis q n E v) (k : ℕ) : 0 ≤ E k := by
  have h := (hb.2.2.2.2 k).2 (v k) (hb.2.2.2.2 k).1
  have hn := hb.2.2.1.norm_eq_one k
  rw [SFLean.Full.W.THW005.formPair_self, inner_self_eq_norm_sq_to_K, hn] at h
  have hE : fieldEnergy (fun _ => 0) (v k) = E k := by
    apply Complex.ofReal_injective
    simpa only [one_pow, RCLike.ofReal_one, mul_one] using h
  rw [← hE, fieldEnergy_zero]
  exact kinetic_nonneg _

theorem distinguished_graph_pair {q : SFLean.Full.Contrib.SUPT.Job}
    {n : ℕ} {E : ℕ → ℝ} {v : ℕ → Jet (energyParameters q).geometry (n+1)}
    (hb : DistinguishedBasis q n E v) (k : ℕ)
    (u : Jet (energyParameters q).geometry (n+1))
    (hu : u ∈ distinguishedDomain (energyParameters q).geometry
      (radius (energyParameters q)) n) :
    inner ℂ ((jetEquiv _ _).symm (v k)) ((jetEquiv _ _).symm u) =
      ((1 + E k : ℝ) : ℂ) * inner ℂ (v k).1 u.1 := by
  have hp : formPair (fun _ => 0) (v k) u =
      (E k : ℂ) * inner ℂ (v k).1 u.1 := by
    rw [SFLean.Full.W.THX001.formPair_star, (hb.2.2.2.2 k).2 u hu]
    simp only [map_mul, Complex.star_def, Complex.conj_ofReal, inner_conj_symm]
  rw [jet_inner, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, ← formPair_zero, hp]
  push_cast
  ring

theorem distinguished_energy_hasSum {q : SFLean.Full.Contrib.SUPT.Job}
    {n : ℕ} {E : ℕ → ℝ} {v : ℕ → Jet (energyParameters q).geometry (n+1)}
    (hb : DistinguishedBasis q n E v)
    (u : Jet (energyParameters q).geometry (n+1))
    (hu : u ∈ distinguishedDomain (energyParameters q).geometry
      (radius (energyParameters q)) n) :
    HasSum (fun k => E k * ‖inner ℂ (v k).1 u.1‖ ^ 2)
      (fieldEnergy (fun _ => 0) u) := by
  let g := (energyParameters q).geometry
  let r := radius (energyParameters q)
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
  have hs := graph_parseval D hD P hP
    (fun k => (jetEquiv g j).symm (v k))
    (fun k => hmem (v k) (hb.2.2.2.2 k).1)
    (fun k => 1 + E k) (fun k => by linarith [distinguished_eigenvalue_nonneg hb k])
    (by simpa only [hp] using hb.2.2.1)
    ((jetEquiv g j).symm u) (hmem u hu) (by simpa only [hp] using hc)
    (fun k l => distinguished_graph_pair hb k (v l) (hb.2.2.2.2 l).1)
    (fun k => distinguished_graph_pair hb k u hu)
  simp only [hp, graph_norm_sq] at hs
  convert hs.sub hmass using 1
  · funext k
    ring
  · rw [fieldEnergy_zero]
    ring

theorem DistinguishedExpansionStatement_holds :
    SFLean.Full.Contrib.ARM.DistinguishedExpansionStatement := by
  intro q _hp n E v hb u hu hn
  have hc : u.1 ∈ (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure := by
    change u.1 ∈ closure (Submodule.span ℂ (range (fun k => (v k).1)) :
      Set (Scalar (energyParameters q).geometry (n+1)))
    rw [hb.2.2.2.1]
    exact subset_closure ⟨u, hu, rfl⟩
  have hm := SFLean.Full.Operators.Fix.Reuse.OPW064.parseval_on_closure
    (fun k => (v k).1) hb.2.2.1 u.1 hc
  have he := distinguished_energy_hasSum hb u hu
  exact ⟨by simpa only [hn, one_pow] using hm, he.summable, he.tsum_eq⟩

end SFLean.Full.W.ARM12
