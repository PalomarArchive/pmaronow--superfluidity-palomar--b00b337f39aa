module

public import SFLean.W.ACAL02.Transport
public import SFLean.W.F2OP001.KernelRows
public import SFLean.W.THW018.CarrierDensity
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID201
open SFLean.Full.Contrib SFLean.Full.Contrib.ACAL SFLean.Full.Contrib.ACAL02
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Thermal.Energy

def nativeKernelValue (q : SUPT.Job) (t : Paths.Duration) (X Y : Config q.N) : ℂ :=
  F2OP001.boseKernelValue q.N (SUPT.length q) (q.alpha / SUPT.density q) t
    (projectConfiguration q X) (projectConfiguration q Y)

theorem nativeKernelValue_memLp (q : SUPT.Job) (t : Paths.Duration) (X : Config q.N) :
    MemLp (nativeKernelValue q t X) 2 (configLaw (energyParameters q).geometry q.N) := by
  have h := F2OP001.boseKernelValue_memLp q.N (SUPT.length q)
    (q.alpha / SUPT.density q) t (projectConfiguration q X)
  rw [FOX002.torusLaw_eq_torusLebesgue] at h
  exact h.comp_measurePreserving (ACAL02.project_preserving q)

def nativeKernelRow (q : SUPT.Job) (t : Paths.Duration) (X : Config q.N) :
    Scalar (energyParameters q).geometry q.N :=
  (nativeKernelValue_memLp q t X).toLp (nativeKernelValue q t X)

theorem nativeKernelRow_ae (q : SUPT.Job) (t : Paths.Duration) (X : Config q.N) :
    nativeKernelRow q t X =ᵐ[configLaw (energyParameters q).geometry q.N]
      nativeKernelValue q t X := (nativeKernelValue_memLp q t X).coeFn_toLp

theorem nativeKernelRow_mem_carrier (q : SUPT.Job)
    (hp : parametersValid (energyParameters q)) (t : Paths.Duration) (X : Config q.N) :
    nativeKernelRow q t X ∈ scalarCarrier (energyParameters q).geometry
      (radius (energyParameters q)) q.N true := by
  rw [THW018.CarrierDensityStatement_holds _ hp.1]
  constructor
  · filter_upwards [nativeKernelRow_ae q t X] with Y hY
    intro hout
    rw [hY]
    have hnot : projectConfiguration q Y ∉
        SFLean.Full.Operators.torusAllowed q.N (SUPT.length q)
          (q.alpha / SUPT.density q) := by
      rw [SFLean.Full.Operators.oaiAllowedEquality]
      exact fun h => hout ((THW018.torus_allowed_project (SUPT.length q)
        (radius (energyParameters q)) q.N Y).mpr h)
    simp only [nativeKernelValue, F2OP001.boseKernelValue,
      FOX002.symmetrizedKernel_zero_right _ _ _ _ _ _ hnot,
      ENNReal.toReal_zero, Complex.ofReal_zero]
  · intro _ π
    have hπ := (THW018.reindex_measurePreserving
      (energyParameters q).geometry q.N π).quasiMeasurePreserving.ae_eq_comp
        (nativeKernelRow_ae q t X)
    filter_upwards [hπ, nativeKernelRow_ae q t X] with Y h1 h2
    exact h1.trans ((F2OP001.boseKernelValue_permute q.N (SUPT.length q)
      (q.alpha / SUPT.density q) t (projectConfiguration q X)
      (projectConfiguration q Y) π).trans h2.symm)

def nativeCarrier (q : SUPT.Job) : Submodule ℂ (Scalar (energyParameters q).geometry q.N) :=
  THW018.carrierSubmodule (energyParameters q).geometry (radius (energyParameters q)) q.N true

theorem nativeCarrier_closed (q : SUPT.Job) :
    IsClosed (nativeCarrier q : Set (Scalar (energyParameters q).geometry q.N)) :=
  Submodule.isClosed_topologicalClosure _

def carrierKernelRow (q : SUPT.Job) (hp : parametersValid (energyParameters q))
    (t : Paths.Duration) (X : Config q.N) : nativeCarrier q :=
  ⟨nativeKernelRow q t X, (THW018.mem_carrierSubmodule _ _ _ _ _).mpr
    (nativeKernelRow_mem_carrier q hp t X)⟩

theorem native_basis_exists (q : SUPT.Job)
    (hp : parametersValid (energyParameters q))
    (d : ThermalData (energyParameters q).geometry)
    (hd : MinmaxBasisStatement (energyParameters q) d)
    (hn : nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) q.N) :
    ∃ e : HilbertBasis ℕ ℂ (nativeCarrier q),
      ∀ k, (e k).val = (d.eigenjet q.N (fun _ => 0) k).1 := by
  let : IsClosed (nativeCarrier q : Set (Scalar (energyParameters q).geometry q.N)) :=
    nativeCarrier_closed q
  let : CompleteSpace (nativeCarrier q) := inferInstance
  have hb := hd q.N hp.2.1 hn (fun _ => 0) zeroField_bounded
  apply CC01.HalfTrace.carrier_basis _ _ hb.2.2.1
  apply SetLike.coe_injective
  change closure (Submodule.span ℂ
    (Set.range (fun k => (d.eigenjet q.N (fun _ => 0) k).1)) :
      Set (Scalar (energyParameters q).geometry q.N)) = _
  rw [hb.2.2.2]
  ext f
  exact (THW018.mem_carrierSubmodule _ _ _ _ f).symm

theorem nativeKernelRow_pairing (q : SUPT.Job) (t : Paths.Duration)
    (X : Config q.N) (f : Scalar (energyParameters q).geometry q.N) :
    Integrable (fun Y => nativeKernelValue q t X Y * f Y)
      (configLaw (energyParameters q).geometry q.N) ∧
    inner ℂ (nativeKernelRow q t X) f =
      ∫ Y, nativeKernelValue q t X Y * f Y
        ∂configLaw (energyParameters q).geometry q.N := by
  have h : (fun Y => inner ℂ (nativeKernelRow q t X Y) (f Y)) =ᵐ[
      configLaw (energyParameters q).geometry q.N]
      (fun Y => nativeKernelValue q t X Y * f Y) := by
    filter_upwards [nativeKernelRow_ae q t X] with Y hY
    simp only [hY, RCLike.inner_apply', nativeKernelValue, F2OP001.boseKernelValue,
      Complex.conj_ofReal]
  exact ⟨(L2.integrable_inner (nativeKernelRow q t X) f).congr h,
    integral_congr_ae h⟩

theorem nativeKernelRow_parseval (q : SUPT.Job)
    (hp : parametersValid (energyParameters q)) (t : Paths.Duration)
    (e : HilbertBasis ℕ ℂ (nativeCarrier q)) (X : Config q.N) :
    (∫⁻ Y, Paths.symmetrizedKernel q.N (SUPT.length q) (q.alpha / SUPT.density q) t
      (projectConfiguration q X) Y ^ 2 ∂Paths.torusLebesgue q.N (SUPT.length q)) =
    ∑' k, ENNReal.ofReal (‖inner ℂ (carrierKernelRow q hp t X) (e k)‖ ^ 2) := by
  have hm : Measurable (fun Y => Paths.symmetrizedKernel q.N (SUPT.length q)
      (q.alpha / SUPT.density q) t (projectConfiguration q X) Y ^ 2) :=
    ((FOX002.symmetrizedKernel_measurable _ _ _ _).comp
      (measurable_const.prodMk measurable_id)).pow_const 2
  rw [← (ACAL02.project_preserving q).lintegral_comp hm]
  calc
    _ = ∫⁻ Y, ENNReal.ofReal (‖nativeKernelValue q t X Y‖ ^ 2)
        ∂configLaw (energyParameters q).geometry q.N := by
      apply lintegral_congr
      intro Y
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      exact congrArg (fun z : ℝ≥0∞ => z ^ 2)
        (F2OP001.boseKernelValue_enorm _ _ _ _ _ _).symm
    _ = ENNReal.ofReal (‖nativeKernelRow q t X‖ ^ 2) :=
      CC01.HalfTrace.integral_sq_norm _ (nativeKernelValue_memLp q t X)
    _ = _ := CC01.HalfTrace.basis_parseval e (carrierKernelRow q hp t X)

end SFLean.Full.W.RESID201
