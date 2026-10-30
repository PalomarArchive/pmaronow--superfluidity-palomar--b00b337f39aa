module

public import SFLean.W.CCAL55.NativeRows

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CCAL55
open SFLean.Full.Contrib SFLean.Full.Contrib.CCAL SFLean.Full.Contrib.CCAL55
open SFLean.Full.Thermal.Energy

theorem halfCoefficient_square (T : Operators.Temperature) (e : EReal)
    (he₁ : e ≠ ⊥) (he₂ : e ≠ ⊤) :
    ENNReal.ofReal (‖(Real.exp (-(T.val⁻¹ / 2) * e.toReal) : ℂ)‖ ^ 2) =
      heatWeight T.val e := by
  rw [heatWeight, ite_eq_right he₂, ite_eq_right he₁,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    pow_two, ← Real.exp_add]
  congr 2
  rw [div_eq_mul_inv]
  ring

theorem nativeRow_parseval (hlaw : ConfigurationLawStatement) (q : SUPC.Job)
    (hq : SUPC.ShapeRange q) (hp : parametersValid (energyParameters q))
    (d : ThermalData (energyParameters q).geometry)
    (hd : MinmaxBasisStatement (energyParameters q) d)
    (hn : nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) q.N)
    (t : Defs.Paths.Duration) (X : Config q.N) :
    ENNReal.ofReal (‖nativeRow hlaw q hq t X‖ ^ 2) =
      ∑' k, ENNReal.ofReal (‖inner ℂ (nativeRow hlaw q hq t X)
        (d.eigenjet q.N (fun _ => 0) k).1‖ ^ 2) := by
  have hb := hd q.N hp.2.1 hn (fun _ => 0) zeroField_bounded
  let v : ℕ → Scalar (energyParameters q).geometry q.N :=
    fun k => (d.eigenjet q.N (fun _ => 0) k).1
  let S := (Submodule.span ℂ (range v)).topologicalClosure
  have hrow : nativeRow hlaw q hq t X ∈ S := by
    change nativeRow hlaw q hq t X ∈ closure
      (Submodule.span ℂ (range v) : Set (Scalar (energyParameters q).geometry q.N))
    rw [hb.2.2.2]
    exact nativeRow_mem_carrier hlaw q hq t X
  obtain ⟨e, he⟩ := CC01.HalfTrace.carrier_basis S v hb.2.2.1 rfl
  have h := CC01.HalfTrace.basis_parseval e (⟨nativeRow hlaw q hq t X, hrow⟩ : S)
  convert h using 1
  · rfl
  · apply tsum_congr
    intro k
    change ENNReal.ofReal (‖inner ℂ (nativeRow hlaw q hq t X) (v k)‖ ^ 2) =
      ENNReal.ofReal (‖inner ℂ (nativeRow hlaw q hq t X) (e k : Scalar _ _)‖ ^ 2)
    rw [he]

theorem HalfKernelExpansionStatement_of_nativeEigenfunctions
    (h : NativeKernelEigenfunctionStatement) : HalfKernelExpansionStatement := by
  intro hlaw hjet hfk q hq hp d hd hn
  have hb := hd q.N hp.2.1 hn (fun _ => 0) zeroField_bounded
  let t := Defs.Paths.halfDuration (Challenge.V2.Stiffness.betaOf q.T)
  have hc (k : ℕ) : ∀ᵐ X ∂configLaw (energyParameters q).geometry q.N,
      inner ℂ (nativeRow hlaw q hq t X) (d.eigenjet q.N (fun _ => 0) k).1 =
        (Real.exp (-t.val * (spectralLevel (energyParameters q).geometry
          (radius (energyParameters q)) q.N (fun _ => 0) k).toReal) : ℂ) *
            (d.eigenjet q.N (fun _ => 0) k).1 X := by
    filter_upwards [h hlaw hjet hfk q hq hp d hd hn k] with X hX
    rw [nativeRow_inner]
    exact hX.2
  filter_upwards [ae_all_iff.mpr hc] with X hX
  rw [nativeRow_squareMass hlaw q hq t X,
    nativeRow_parseval hlaw q hq hp d hd hn t X]
  unfold nativeHeatDensity
  apply tsum_congr
  intro k
  rw [hX k, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  exact halfCoefficient_square q.T _ (hb.1 k).1 (hb.1 k).2

end SFLean.Full.W.CCAL55
