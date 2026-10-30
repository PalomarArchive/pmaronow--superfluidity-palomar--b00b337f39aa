module

public import SFLean.W.ARM09.DomainTransport
public import SFLean.W.LTX007.Transport
public import SFLean.W.THW018.CarrierDensity
public import SFLean.Full.Operators.Easy

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM09
open SFLean.Full.Thermal.Energy

theorem zero_field_energy {g : Geometry} {j : ℕ} (u : Jet g j) :
    fieldEnergy (fun _ => 0) u = kinetic u := by
  simp [fieldEnergy, potential, particleSum]

theorem spectralLevel_transport (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ) (k : ℕ) :
    spectralLevel (.torus L) r j (fun _ => 0) k =
      SFLean.Full.Operators.minmax SFLean.Full.Operators.scalar
        (SFLean.Full.Operators.torusFormDomain j L r) SFLean.Full.Operators.kinetic k := by
  change SFLean.Full.Operators.minmax Prod.fst (formDomain (.torus L) r j univ true)
    (fieldEnergy (fun _ => 0)) k = _
  apply Eq.symm
  apply LTX007.minmax_linear_transport (jetMap j L) (jetMap_injective j L)
    Prod.fst SFLean.Full.Operators.scalar _ _ _ _ (OrderIso.refl EReal)
  · intro u hu
    rw [← jetMap_domain]
    exact ⟨u, hu, rfl⟩
  · intro v hv
    rw [← jetMap_domain] at hv
    exact hv
  · exact jetMap_scalar_norm j L
  · intro u _
    simp only [OrderIso.refl_apply, zero_field_energy, jetMap_kinetic]

theorem partition_transport (p : Parameters) (L : OAI.HardSphere.Length)
    (hgeom : p.geometry = .torus L) (hT : 0 < p.T) (j : ℕ) (hj : j ≠ 0) :
    partition p j (fun _ => 0) =
      SFLean.Full.Operators.torusPartition j L (radius p) ⟨p.T, hT⟩ 0 := by
  unfold partition SFLean.Full.Operators.torusPartition SFLean.Full.Operators.partition
    SFLean.Full.Operators.heatSum
  rw [ite_eq_right hj, SFLean.Full.Operators.twisted_zero]
  apply tsum_congr
  intro k
  rw [hgeom, spectralLevel_transport]
  simp only [heatWeight, SFLean.Full.Operators.heatWeight,
    div_eq_mul_inv, neg_mul, mul_comm, mul_neg]

theorem torusAllowed_nonempty (L : OAI.HardSphere.Length) (r : ℝ) (j : ℕ)
    (hg : geometryValid (.torus L)) (hne : nonzeroSector (.torus L) r j) :
    (SFLean.Full.Operators.torusAllowed j L r).Nonempty := by
  obtain ⟨u, hu, hn⟩ := hne
  have hc : u.1 ∈ scalarCarrier (.torus L) r j true := subset_closure ⟨u, hu, rfl⟩
  have hs := (THW018.scalarCarrier_subset_physicalScalar (.torus L) hg r j true hc).1
  by_contra hempty
  have hz : u.1 = 0 := by
    apply Lp.ext
    filter_upwards [hs, Lp.coeFn_zero ℂ 2 (configLaw (.torus L) j)] with X hX h0
    rw [h0]
    apply hX
    intro hXallowed
    apply hempty
    refine ⟨OAI.HardSphere.project j L X, ?_⟩
    rw [SFLean.Full.Operators.oaiAllowedEquality]
    exact (THW003.allowed_project_iff j L r X).mp hXallowed
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

end SFLean.Full.W.ARM09
