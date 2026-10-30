module

public import SFLean.W.F2OP007.FormTransport
public import SFLean.W.THW003.Identification
public import SFLean.W.THW018.CarrierDensity

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID201
open SFLean.Full.Thermal.Energy

theorem scalarTransport_project (j : ℕ) (L : OAI.HardSphere.Length)
    (f : Scalar (.torus L) j) :
    (fun X => THW003.scalarTransport j L f (OAI.HardSphere.project j L X))
      =ᵐ[configLaw (.torus L) j] f := by
  have h := Lp.coeFn_compMeasurePreserving (THW003.scalarTransport j L f)
    (THW003.project_preserving j L)
  change (THW003.scalarTransport j L).symm (THW003.scalarTransport j L f)
    =ᵐ[configLaw (.torus L) j] _ at h
  simpa only [LinearIsometryEquiv.symm_apply_apply, Function.comp_def] using h.symm

theorem scalarTransport_bosonic (j : ℕ) (L : OAI.HardSphere.Length)
    (f : Scalar (.torus L) j)
    (hf : ∀ π : Equiv.Perm (Fin j),
      (fun X => f (fun i => X (π i))) =ᵐ[configLaw (.torus L) j] f) :
    OAI.HardSphere.bosonic (THW003.scalarTransport j L f) := by
  intro π
  have h : THW003.scalarTransport j L f =ᵐ[THW003.quotientLaw j L]
      (fun X => f (OAI.HardSphere.representative j L X)) :=
    Lp.coeFn_compMeasurePreserving f (THW003.representative_preserving j L)
  have hπ := (OAI.HardSphere.measurePreserving_permute (L := L) π).quasiMeasurePreserving.ae_eq_comp h
  have hs := (THW003.representative_preserving j L).quasiMeasurePreserving.ae (hf π)
  filter_upwards [hπ, h, hs] with X h1 h2 h3
  exact h1.trans (h3.trans h2.symm)

theorem symmetric_test_native {j : ℕ} {L : OAI.HardSphere.Length} {r : ℝ}
    (D : OAI.HardSphere.SmoothTest j L r)
    (hD : ∀ (π : Equiv.Perm (Fin j)) X,
      D.toFun (OAI.HardSphere.permuteConfiguration π X) = D.toFun X) :
    (THW003.jetTransport j L).symm D.jet ∈ smoothCore (.torus L) r j univ true := by
  let f := D.toFun ∘ OAI.HardSphere.project j L
  have he (p : Direction j) : derivative j f p =
      OAI.HardSphere.coordDerivative j L D.toFun p ∘ OAI.HardSphere.project j L := by
    funext X
    exact (OAI.HardSphere.coordDerivative_project D.toFun p X).symm
  have hf : MemLp f 2 (configLaw (.torus L) j) :=
    D.memLp.comp_measurePreserving (THW003.project_preserving j L)
  have hd (p : Direction j) : MemLp (derivative j f p) 2 (configLaw (.torus L) j) := by
    rw [he]
    exact (D.partial_memLp p).comp_measurePreserving (THW003.project_preserving j L)
  let u : Jet (.torus L) j := (hf.toLp f, fun p => (hd p).toLp (derivative j f p))
  have hcore : u ∈ smoothCore (.torus L) r j univ true := by
    refine ⟨f, D.smooth, THW018.torus_lift_periodic L j D.toFun, trivial, ?_, ?_, hf, hd, rfl⟩
    · intro X hX
      exact (THW003.allowed_project_iff j L r X).mpr
        (D.support_allowed (tsupport_comp_subset_preimage D.toFun
          (OAI.HardSphere.continuous_project j L) hX))
    · intro _ π X
      exact hD π (OAI.HardSphere.project j L X)
  have hu : THW003.jetTransport j L u = D.jet := by
    apply Prod.ext
    · exact THW003.scalarTransport_toLp_eq hf D.memLp (fun _ => rfl)
    · funext p
      exact THW003.scalarTransport_toLp_eq (hd p) (D.partial_memLp p)
        (fun X => (congrFun (he p) X).symm)
  rwa [← hu, ContinuousLinearEquiv.symm_apply_apply]

theorem symmetric_donor_native {j : ℕ} {L : OAI.HardSphere.Length} {r : ℝ}
    (v : OAI.HardSphere.Jet j L)
    (hv : v ∈ OAI.HardSphere.groundFormSubmodule j L r) :
    (THW003.jetTransport j L).symm v ∈ formDomain (.torus L) r j univ true := by
  have hc : v ∈ closure (OPW003.symmetricTestJets j L r) := by
    rw [OPW003.closure_symmetricTestJets]
    exact hv
  apply map_mem_closure (THW003.jetTransport j L).symm.continuous hc
  rintro _ ⟨D, hD, rfl⟩
  exact symmetric_test_native D hD

theorem native_donor_pair (j : ℕ) (L : OAI.HardSphere.Length)
    (u v : Jet (.torus L) j) :
    OAI.HardSphere.Variational.gradientPairing
      (THW003.jetTransport j L u) (THW003.jetTransport j L v) =
      ∑ p : Direction j, inner ℂ (u.2 p) (v.2 p) := by
  apply Finset.sum_congr rfl
  intro p _
  exact (THW003.scalarTransport j L).inner_map_map _ _

theorem native_donor_ground {j : ℕ} {L : OAI.HardSphere.Length} {r : ℝ}
    (hg : geometryValid (.torus L)) (u : Jet (.torus L) j)
    (hu : u ∈ formDomain (.torus L) r j univ true) :
    THW003.jetTransport j L u ∈ OAI.HardSphere.groundFormSubmodule j L r := by
  apply OAI.HardSphere.mem_groundFormSubmodule.mpr
  constructor
  · rw [← THW003.jetTransport_formDomain j L r]
    exact ⟨u, bosonicDomain_subset_labelled _ _ _ _ hu, rfl⟩
  · exact scalarTransport_bosonic j L u.1
      ((THW018.scalarCarrier_subset_physicalScalar (.torus L) hg r j true
        (subset_closure ⟨u, hu, rfl⟩)).2 rfl)

theorem native_full_weak_equation {j : ℕ} {L : OAI.HardSphere.Length} {r e : ℝ}
    (hg : geometryValid (.torus L)) (u : Jet (.torus L) j)
    (hu : weakEigenvector (.torus L) r j (fun _ => 0) e u) :
    ∀ v ∈ OAI.HardSphere.dirichletDomain j L r,
      OAI.HardSphere.Variational.gradientPairing (THW003.jetTransport j L u) v =
        (e : ℂ) * inner ℂ (THW003.jetTransport j L u).1 v.1 := by
  let U := THW003.jetTransport j L u
  have hU := native_donor_ground hg u hu.1
  obtain ⟨hUd, hUb⟩ := OAI.HardSphere.mem_groundFormSubmodule.mp hU
  have hsym (v : OAI.HardSphere.Jet j L)
      (hv : v ∈ OAI.HardSphere.groundFormSubmodule j L r) :
      OAI.HardSphere.Variational.gradientPairing U v = (e : ℂ) * inner ℂ U.1 v.1 := by
    let w := (THW003.jetTransport j L).symm v
    have hw := symmetric_donor_native v hv
    have hvw : THW003.jetTransport j L w = v :=
      (THW003.jetTransport j L).apply_symm_apply v
    rw [← hvw, native_donor_pair, THW003.jetTransport_scalar,
      THW003.jetTransport_scalar, (THW003.scalarTransport j L).inner_map_map]
    have h := congrArg (starRingEnd ℂ) (hu.2 w hw)
    simpa only [formPair, particleSum, Finset.sum_const_zero, Complex.ofReal_zero,
      zero_mul, integral_zero, sub_zero, map_sum, map_mul, Complex.conj_ofReal,
      inner_conj_symm] using h
  have hperm (π : Equiv.Perm (Fin j)) : OAI.HardSphere.permutationJet π U = U :=
    OAI.HardSphere.dirichlet_scalar_injective
      (OAI.HardSphere.permutationJet_mem_domain π hUd) hUd
      ((OAI.HardSphere.bosonic_iff_pullback U.1).mp hUb π)
  intro v hv
  let w : OAI.HardSphere.Jet j L :=
    ∑ π : Equiv.Perm (Fin j), OAI.HardSphere.permutationJet π v
  have hwd : w ∈ OAI.HardSphere.dirichletDomain j L r :=
    (OAI.HardSphere.dirichletSubmodule j L r).sum_mem
      (fun π _ => OAI.HardSphere.permutationJet_mem_domain π hv)
  have hwb : OAI.HardSphere.bosonic w.1 := by
    dsimp only [w]
    rw [Prod.fst_sum]
    exact OAI.HardSphere.bosonic_sum_permutationPullback v.1
  have hgp (π : Equiv.Perm (Fin j)) :
      OAI.HardSphere.Variational.gradientPairing U (OAI.HardSphere.permutationJet π v) =
        OAI.HardSphere.Variational.gradientPairing U v := by
    conv_lhs => rw [← hperm π]
    exact OAI.HardSphere.gradientPairing_permutationJet π U v
  have hip (π : Equiv.Perm (Fin j)) :
      inner ℂ U.1 (OAI.HardSphere.permutationJet π v).1 = inner ℂ U.1 v.1 := by
    calc
      _ = inner ℂ (OAI.HardSphere.permutationPullback π U.1)
          (OAI.HardSphere.permutationPullback π v.1) := by
        rw [(OAI.HardSphere.bosonic_iff_pullback U.1).mp hUb π]
        rfl
      _ = _ := OAI.HardSphere.inner_permutationPullback π U.1 v.1
  have he := hsym w (OAI.HardSphere.mem_groundFormSubmodule.mpr ⟨hwd, hwb⟩)
  simp only [w, OAI.HardSphere.gradientPairing_sum_right, hgp, Prod.fst_sum,
    inner_sum, hip, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  apply mul_left_cancel₀ (show (Fintype.card (Equiv.Perm (Fin j)) : ℂ) ≠ 0 by
    exact_mod_cast Fintype.card_ne_zero)
  rw [he]
  ring

theorem native_eigenvalue_nonneg {g : Geometry} {j : ℕ} {r e : ℝ}
    (u : Jet g j) (hu : weakEigenvector g r j (fun _ => 0) e u) (hn : ‖u.1‖ = 1) :
    0 ≤ e := by
  have he := congrArg Complex.re (hu.2 u hu.1)
  simp only [formPair, particleSum, Finset.sum_const_zero, Complex.ofReal_zero,
    zero_mul, integral_zero, sub_zero, inner_self_eq_norm_sq_to_K, hn] at he
  have he' : kinetic u = e := by simpa [kinetic, ← Complex.ofReal_pow] using he
  exact he' ▸ kinetic_nonneg u

theorem native_donor_heat {j : ℕ} {L : OAI.HardSphere.Length} {r e : ℝ}
    (hg : geometryValid (.torus L)) (u : Jet (.torus L) j)
    (hu : weakEigenvector (.torus L) r j (fun _ => 0) e u) (he : 0 ≤ e)
    (t : ℝ) (ht : 0 < t) :
    OAI.HardSphere.formHeat j L r t (THW003.scalarTransport j L u.1) =
      (Real.exp (-t * e) : ℂ) • THW003.scalarTransport j L u.1 :=
  F2OP007.donor_formHeat_weak_eigen j L r e (THW003.jetTransport j L u)
    (OAI.HardSphere.mem_groundFormSubmodule.mp (native_donor_ground hg u hu.1)).1 he
    (native_full_weak_equation hg u hu) t ht

end SFLean.Full.W.RESID201
