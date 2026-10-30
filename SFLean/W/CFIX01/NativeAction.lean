module

public import SFLean.W.CFIX01.HeatAction
public import SFLean.W.CFIX.Dictionaries
public import SFLean.W.CCAL55.NativeRows
public import SFLean.W.CRM03.CarrierTools

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFIX01
open SFLean.Full.Contrib SFLean.Full.Contrib.CCAL SFLean.Full.Contrib.CCAL55
open SFLean.Full.Thermal.Energy

theorem radius_eq (q : SUPC.Job) (hq : SUPC.ShapeRange q) :
    radius (energyParameters q) = q.alpha / SUPC.density q := by
  rw [radius, SFLean.Full.W.CCAL.energy_density q hq]
  rfl

theorem canonical_pair (q : SUPC.Job) (v u : Jet (energyParameters q).geometry q.N) :
    Operators.kineticPair (CCAL54.jetTransport q.N v) (CCAL54.jetTransport q.N u) =
      formPair (fun _ => 0) v u := by
  simp [Operators.kineticPair, CCAL54.jetTransport_gradient,
    LinearIsometryEquiv.inner_map_map, formPair, particleSum]

theorem canonical_weakEigenvector (q : SUPC.Job) (e : ℝ)
    (u : Jet (energyParameters q).geometry q.N)
    (hu : weakEigenvector (energyParameters q).geometry (radius (energyParameters q))
      q.N (fun _ => 0) e u) :
    CCAL54.jetTransport q.N u ∈ Operators.containerFormDomain q.N (SUPC.region q)
      (radius (energyParameters q)) ∧
    ∀ v ∈ Operators.containerFormDomain q.N (SUPC.region q) (radius (energyParameters q)),
      Operators.kineticPair v (CCAL54.jetTransport q.N u) =
        (e : ℂ) * inner ℂ (Operators.scalar v)
          (Operators.scalar (CCAL54.jetTransport q.N u)) := by
  have hD (w : Jet (energyParameters q).geometry q.N) :
      w ∈ formDomain (energyParameters q).geometry (radius (energyParameters q)) q.N univ true ↔
        CCAL54.jetTransport q.N w ∈ Operators.containerFormDomain q.N (SUPC.region q)
          (radius (energyParameters q)) := by
    rw [← CCAL54.euclideanFormDomain_true]
    exact CCAL54.jetTransport_mem_domain q.N (SUPC.region q) (radius (energyParameters q)) true w
  refine ⟨(hD u).mp hu.1, ?_⟩
  intro v hv
  let w : Jet (energyParameters q).geometry q.N := (CCAL54.jetTransport q.N).symm v
  have hwv : CCAL54.jetTransport q.N w = v := (CCAL54.jetTransport q.N).apply_symm_apply v
  have hw : w ∈ formDomain (energyParameters q).geometry
      (radius (energyParameters q)) q.N univ true := (hD w).mpr (hwv.symm ▸ hv)
  calc
    _ = Operators.kineticPair (CCAL54.jetTransport q.N w) (CCAL54.jetTransport q.N u) :=
      congrArg (fun z => Operators.kineticPair z (CCAL54.jetTransport q.N u)) hwv.symm
    _ = formPair (fun _ => 0) w u := canonical_pair q w u
    _ = (e : ℂ) * inner ℂ w.1 u.1 := hu.2 w hw
    _ = _ := by
      rw [← hwv, CCAL54.jetTransport_scalar, CCAL54.jetTransport_scalar,
        LinearIsometryEquiv.inner_map_map]

theorem canonical_scalar_rep (j : ℕ) (f : Scalar (.container univ) j) :
    ∀ᵐ X ∂configLaw (.container univ) j,
      CCAL54.scalarTransport j f (CCAL55.nativeAmbient j X) = f X := by
  exact (CCAL54.ambient_preserving j).quasiMeasurePreserving.ae_eq_comp
    (CFIX.scalarTransport_rep j f)

theorem native_kernel_integral (hlaw : ConfigurationLawStatement) (q : SUPC.Job)
    (t : Defs.Paths.Duration) (f : Scalar (energyParameters q).geometry q.N)
    (X : Config q.N) :
    (∫ Y, nativeKernel q t X Y * f Y ∂configLaw (energyParameters q).geometry q.N) =
      ∫ Y, SFLean.Full.Fix2.OP.containerKernel q.N (SUPC.region q)
        (q.alpha / SUPC.density q) t.val (CCAL55.nativeAmbient q.N X) Y *
          CCAL54.scalarTransport q.N f Y ∂Operators.ambientLaw q.N := by
  rw [← (CCAL55.nativeAmbient_preserving hlaw q).integral_comp
    (CCAL54.ambientEquiv q.N).toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [canonical_scalar_rep q.N f] with Y hY
  rw [CCAL55.nativeKernel_eq_fixed, hY]

theorem native_kernel_on_weakEigenvector (hlaw : ConfigurationLawStatement)
    (q : SUPC.Job) (hq : SUPC.ShapeRange q)
    (hp : parametersValid (energyParameters q))
    (hn : nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) q.N)
    (t : Defs.Paths.Duration) (e : ℝ) (u : Jet (energyParameters q).geometry q.N)
    (hu : weakEigenvector (energyParameters q).geometry (radius (energyParameters q))
      q.N (fun _ => 0) e u) :
    ∀ᵐ X ∂configLaw (energyParameters q).geometry q.N,
      Integrable (fun Y => nativeKernel q t X Y * u.1 Y)
        (configLaw (energyParameters q).geometry q.N) ∧
      (∫ Y, nativeKernel q t X Y * u.1 Y ∂configLaw (energyParameters q).geometry q.N) =
        (Real.exp (-t.val * e) : ℂ) * u.1 X := by
  have hne : (Operators.containerAllowed q.N (SUPC.region q)
      (radius (energyParameters q))).Nonempty := by
    obtain ⟨X, hX⟩ := CRM03.allowed_nonempty_of_sector _ hp.1 _ q.N hn
    refine ⟨CCAL54.ambientEquiv q.N X, ?_⟩
    exact (CCAL54.ambient_allowed q.N (SUPC.region q) (radius (energyParameters q)) X).mpr hX
  have hrad : 0 < radius (energyParameters q) := div_pos hp.2.2.1 hp.2.2.2.2
  have hweak := canonical_weakEigenvector q e u hu
  have haction := kernel_on_weakEigenvector q.N hp.2.1 (SUPC.region q)
    (radius (energyParameters q)) (SUPC.region_open q hq) (SUPC.region_bounded q hq)
    hrad hne t.val t.property e (CCAL54.jetTransport q.N u) hweak.1 hweak.2
  rw [radius_eq q hq] at haction
  have hscalar := canonical_scalar_rep q.N u.1
  have hpull := (CCAL55.nativeAmbient_preserving hlaw q).quasiMeasurePreserving.ae_eq_comp
    haction
  filter_upwards [hpull, hscalar] with X hX hs
  refine ⟨CCAL55.nativeKernel_mul_integrable hlaw q hq t X u.1, ?_⟩
  rw [native_kernel_integral hlaw q t u.1 X]
  exact hX.trans (congrArg ((Real.exp (-t.val * e) : ℂ) * ·) hs)

end SFLean.Full.W.CFIX01
