module

public import SFLean.W.CRM10.CoreTransport
public import SFLean.W.LTX007.Transport
public import SFLean.W.THW018.CarrierBasic
public import SFLean.Full.Operators.Easy

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CRM10
open SFLean.Full.Thermal.Energy

theorem zero_field_energy {g : Geometry} {j : ℕ} (u : Jet g j) :
    fieldEnergy (fun _ => 0) u = kinetic u := by
  simp [fieldEnergy, potential, particleSum]

theorem spectralLevel_transport (U : Set Point) (j : ℕ) (r : ℝ) (k : ℕ) :
    spectralLevel (.container U) r j (fun _ => 0) k =
      Operators.minmax Operators.scalar
        (Operators.containerFormDomain j (WithLp.ofLp ⁻¹' U) r) Operators.kinetic k := by
  change Operators.minmax Prod.fst (formDomain (.container U) r j univ true)
    (fieldEnergy (fun _ => 0)) k = _
  apply Eq.symm
  apply LTX007.minmax_linear_transport (jetEquiv U j).toLinearMap (jetEquiv U j).injective
    Prod.fst Operators.scalar _ _ _ _ (OrderIso.refl EReal)
  · intro u hu
    rw [← symmetric_domain_transport]
    exact ⟨u, hu, rfl⟩
  · intro v hv
    rw [← symmetric_domain_transport] at hv
    exact hv
  · exact jetEquiv_scalar_norm U j
  · intro u _
    change (fieldEnergy (fun _ => 0) u : EReal) =
      (Operators.kinetic (jetEquiv U j u) : EReal)
    rw [zero_field_energy, jetEquiv_kinetic]

theorem partition_transport (p : Parameters) (U : Set Point)
    (hgeom : p.geometry = .container U) (hT : 0 < p.T) (j : ℕ) (hj : j ≠ 0) :
    partition p j (fun _ => 0) =
      Operators.containerPartition j (WithLp.ofLp ⁻¹' U) (radius p) ⟨p.T, hT⟩ 0 0 0 := by
  unfold partition Operators.containerPartition Operators.partition Operators.heatSum
  rw [ite_eq_right hj, Operators.rotating_zero]
  apply tsum_congr
  intro k
  rw [hgeom, spectralLevel_transport]
  simp only [heatWeight, Operators.heatWeight,
    div_eq_mul_inv, neg_mul, mul_comm, mul_neg]

theorem containerAllowed_nonempty (U : Set Point) (r : ℝ) (j : ℕ)
    (hg : geometryValid (.container U)) (hne : nonzeroSector (.container U) r j) :
    (Operators.containerAllowed j (WithLp.ofLp ⁻¹' U) r).Nonempty := by
  obtain ⟨u, hu, hn⟩ := hne
  have hc : u.1 ∈ scalarCarrier (.container U) r j true := subset_closure ⟨u, hu, rfl⟩
  have hs := (THW018.scalarCarrier_subset_physicalScalar (.container U) hg r j true hc).1
  by_contra hempty
  have hz : u.1 = 0 := by
    apply Lp.ext
    filter_upwards [hs, Lp.coeFn_zero ℂ 2 (configLaw (.container U) j)] with X hX h0
    rw [h0]
    apply hX
    intro hXallowed
    exact hempty ⟨flatEquiv j X, (allowed_flat U r j X).mpr hXallowed⟩
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

end SFLean.Full.W.CRM10
