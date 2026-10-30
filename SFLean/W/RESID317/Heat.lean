module

public import SFLean.W.ARM04.HeatComparison
public import SFLean.W.CFD04.Core
public import SFLean.W.CMM06.ContainerSpectrum
public import SFLean.W.LTX007.Transport
public import SFLean.W.THW018.CarrierBasic

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID317

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CFD (pointEquiv)

theorem container_spectralLevel_transport (U : Set SFLean.Full.Defs.Paths.R3)
    (j : ℕ) (r : ℝ) (k : ℕ) :
    spectralLevel (.container (pointEquiv ⁻¹' U)) r j (fun _ => 0) k =
      SFLean.Full.Operators.minmax SFLean.Full.Operators.scalar
        (SFLean.Full.Operators.containerFormDomain j U r)
        SFLean.Full.Operators.kinetic k := by
  change SFLean.Full.Operators.minmax Prod.fst
    (formDomain (.container (pointEquiv ⁻¹' U)) r j univ true)
    (fieldEnergy (fun _ => 0)) k = _
  apply Eq.symm
  apply LTX007.minmax_linear_transport (CFD04.jetTransport U j).toLinearMap
    (CFD04.jetTransport U j).injective Prod.fst SFLean.Full.Operators.scalar
    _ _ _ _ (OrderIso.refl EReal)
  · intro u hu
    rw [← CFD04.jetTransport_formDomain]
    exact ⟨u, hu, rfl⟩
  · intro v hv
    rw [← CFD04.jetTransport_formDomain] at hv
    exact hv
  · intro u
    change ‖SFLean.Full.Operators.scalar (CFD04.jetTransport U j u)‖ = ‖u.1‖
    rw [CFD04.jetTransport_scalar, LinearIsometryEquiv.norm_map]
  · intro u _
    simp [OrderIso.refl_apply, CFD04.jetTransport_kinetic,
      fieldEnergy, potential, particleSum]

theorem allowed_nonempty_of_nonzeroSector (g : Geometry) (hg : geometryValid g)
    (r : ℝ) (j : ℕ) (hn : nonzeroSector g r j) :
    (allowed g r j univ).Nonempty := by
  obtain ⟨u, hu, hnorm⟩ := hn
  have hs := (THW018.scalarCarrier_subset_physicalScalar g hg r j true
    (subset_closure ⟨u, hu, rfl⟩)).1
  by_contra hempty
  have hz : u.1 = 0 := by
    apply Lp.ext
    filter_upwards [hs, Lp.coeFn_zero ℂ 2 (configLaw g j)] with X hX h0
    rw [h0]
    exact hX (fun h => hempty ⟨X, h⟩)
  rw [hz, norm_zero] at hnorm
  exact zero_ne_one hnorm

theorem container_heat_finite (U : Set SFLean.Full.Defs.Paths.R3)
    (hg : geometryValid (.container (pointEquiv ⁻¹' U)))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (j : ℕ) (hj : 0 < j) (r : ℝ) (hr : 0 < r)
    (hn : nonzeroSector (.container (pointEquiv ⁻¹' U)) r j)
    (T : ℝ) (hT : 0 < T) :
    (∑' k, heatWeight T
      (spectralLevel (.container (pointEquiv ⁻¹' U)) r j (fun _ => 0) k)) ≠ ⊤ := by
  obtain ⟨X, hX⟩ := allowed_nonempty_of_nonzeroSector _ hg r j hn
  have hne : (SFLean.Full.Operators.containerAllowed j U r).Nonempty :=
    ⟨(CFD04.coordinates j).symm X, (CFD04.coordinates_allowed U j r _).mp
      (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hX)⟩
  have h := CMM06.Container.heat_finite j hj U r hU hb hr hne T⁻¹ (inv_pos.mpr hT)
  convert h using 1
  unfold SFLean.Full.Operators.heatSum
  apply tsum_congr
  intro k
  rw [container_spectralLevel_transport]
  simp only [heatWeight, SFLean.Full.Operators.heatWeight, div_eq_mul_inv,
    neg_mul, mul_neg, mul_comm]

theorem zeroField_partition_ne_top (p : Parameters) (hp : parametersValid p)
    (hn : nonzeroSector p.geometry (radius p) p.N)
    (T : ℝ) (hT : 0 < T) :
    partition { p with T := T } p.N (fun _ => 0) ≠ ⊤ := by
  cases hgeom : p.geometry with
  | torus L =>
    have hcomp := ARM04.torus_heat_comparison { p with T := T } L hgeom hT
      p.N (fun _ => 0) 0
      ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
      (fun _ => le_rfl) le_rfl
    simpa only [hgeom] using ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcomp
  | container V =>
    let U : Set SFLean.Full.Defs.Paths.R3 := pointEquiv.symm ⁻¹' V
    have hV : pointEquiv ⁻¹' U = V := by
      ext x
      exact Iff.rfl
    have hg : geometryValid (.container (pointEquiv ⁻¹' U)) := by
      rw [hV, ← hgeom]
      exact hp.1
    have ho : IsOpen U := by
      exact (show IsOpen V from (hgeom ▸ hp.1).1.1).preimage
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
    have hb : Bornology.IsBounded U := by
      have he : U = WithLp.toLp 2 '' V := by
        ext x
        constructor
        · intro hx
          exact ⟨WithLp.ofLp x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact hx
      rw [he]
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.lipschitzWith.isBounded_image
        (show Bornology.IsBounded V from (hgeom ▸ hp.1).1.2.1)
    have hr : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
    have hn' : nonzeroSector (.container (pointEquiv ⁻¹' U)) (radius p) p.N := by
      rwa [hV, ← hgeom]
    have hh := container_heat_finite U hg ho hb p.N hp.2.1 (radius p) hr hn' T hT
    simpa only [partition, ite_eq_right (Nat.ne_of_gt hp.2.1), radius, density,
      hgeom, hV] using hh

end SFLean.Full.W.RESID317
