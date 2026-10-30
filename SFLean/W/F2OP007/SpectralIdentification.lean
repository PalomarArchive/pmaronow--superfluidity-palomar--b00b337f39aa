module

public import SFLean.W.F2OP007.FormTransport
public import SFLean.W.F2OP007.SpectralData

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology BigOperators

namespace SFLean.Full.W.F2OP007

open SFLean.Full.Operators

theorem torus_heat_spectral_action (N : ℕ) (hN : 0 < N) (L : Length) (a : ℝ)
    (ha : 0 < a) (hne : (torusAllowed N L a).Nonempty) (t : ℝ) (ht : 0 < t) (k : ℕ) :
    heatOperator (torusFormDomain N L a) kinetic kineticPair t
        (scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair k)) =
      (Real.exp (-t * (minmax scalar (torusFormDomain N L a) kinetic k).toReal) : ℂ) •
        scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair k) := by
  classical
  have hs := torus_heat_series_summable N hN L a ha hne t ht
  have hon := (spectralJets_spec _ _ _ (torus_minmax_exists N hN L a ha hne)).2.2.1
  rw [heatOperator, tsum_apply hs, tsum_eq_single k]
  · simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hon.norm_eq_one]
  · intro j hj
    simp [InnerProductSpace.rankOne_apply, hon.inner_eq_zero hj]

theorem donor_heat_spectral_action (N : ℕ) (hN : 0 < N) (L : Length) (a : ℝ)
    (ha : 0 < a) (hne : (torusAllowed N L a).Nonempty) (t : ℝ) (ht : 0 < t) (k : ℕ) :
    OAI.HardSphere.formHeat N L a t
        (scalarTransport N L
          (scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair k))) =
      (Real.exp (-t * (minmax scalar (torusFormDomain N L a) kinetic k).toReal) : ℂ) •
        scalarTransport N L (scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair k)) := by
  let u := spectralJets (torusFormDomain N L a) kinetic kineticPair
  have hu := spectralJets_spec _ _ _ (torus_minmax_exists N hN L a ha hne)
  have hE : 0 ≤ (minmax scalar (torusFormDomain N L a) kinetic k).toReal :=
    eigenfamily_lowerBound _ kinetic kineticPair _ _ 0 (kineticPairLaws _) hu.2
      (fun v _ => by simpa only [zero_mul] using kinetic_nonnegative v) k
  have hUk : oaiJetMap (scalarTransport N L) (u k) ∈
      OAI.HardSphere.groundFormSubmodule N L a := by
    change oaiJetMap (scalarTransport N L) (u k) ∈
      (OAI.HardSphere.groundFormSubmodule N L a : Set _)
    rw [← donorJet_domain N L a]
    exact ⟨u k, hu.2.1 k, rfl⟩
  exact donor_formHeat_weak_eigen N L a _ _
    (OAI.HardSphere.mem_groundFormSubmodule.mp hUk).1 hE
    (full_weak_eigen_equation N L a _ (u k) (hu.2.1 k) (hu.2.2.2.2.2 k)) t ht

theorem torus_heat_eq_donor (N : ℕ) (hN : 0 < N) (L : Length) (a : ℝ)
    (ha : 0 < a) (hne : (torusAllowed N L a).Nonempty) (t : ℝ) (ht : 0 < t)
    (f : torusSpace N L a) :
    scalarTransport N L (heatOperator (torusFormDomain N L a) kinetic kineticPair t
      (f : TorusL2 N L)) = OAI.HardSphere.formHeat N L a t
        (scalarTransport N L (f : TorusL2 N L)) := by
  let T := (scalarTransport N L).toContinuousLinearEquiv.toContinuousLinearMap
  let A := heatOperator (torusFormDomain N L a) kinetic kineticPair t
  let B := OAI.HardSphere.formHeat N L a t
  let R := T.comp A - B.comp T
  let v (k : ℕ) := scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair k)
  have hs := spectralJets_spec _ _ _ (torus_minmax_exists N hN L a ha hne)
  have hspan : Submodule.span ℂ (Set.range v) ≤ R.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change scalarTransport N L (A (v k)) - B (scalarTransport N L (v k)) = 0
    rw [torus_heat_spectral_action N hN L a ha hne t ht k,
      (scalarTransport N L).map_smul,
      donor_heat_spectral_action N hN L a ha hne t ht k]
    exact sub_self _
  have hclosure := (Submodule.span ℂ (Set.range v)).topologicalClosure_minimal
    hspan R.isClosed_ker
  have hf : (f : TorusL2 N L) ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    rw [hs.2.2.2.1]
    exact f.property
  have hz := hclosure hf
  change scalarTransport N L (A (f : TorusL2 N L)) -
    B (scalarTransport N L (f : TorusL2 N L)) = 0 at hz
  exact sub_eq_zero.mp hz

end SFLean.Full.W.F2OP007
