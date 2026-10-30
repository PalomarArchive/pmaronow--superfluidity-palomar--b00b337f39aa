module

public import SFLean.Full.Contrib.AMM.TraceLeaves
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AMM
open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Slab

theorem FieldIntegrationStatement_holds : SFLean.Full.Contrib.AMM.FieldIntegrationStatement := by
  intro a ha C hthermal hW hderivative hexpect J hJ
  let q := SFLean.Full.Contrib.SUPT.native a.q
  let f (u : ℝ) := Real.log (fieldPartition q J (fun x => u*field a x)).toReal
  let B := (beta q/delta q)*C*SFLean.Full.Contrib.SUPT.density a.q*a.A.card*
    finiteEta a.k q a.E a.lam a.nstar
  let d (u : ℝ) := beta q * ∫ X, ∑ i : Fin J, field a (X i)
    ∂fieldEquilibrium q J (fun x => u*field a x)
  have hdu (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : HasDerivWithinAt f (d u) (Icc 0 1) u :=
    (hderivative J hJ (field a) hW u hu).2
  have hdc : ContinuousOn f (Icc 0 1) := fun u hu => (hdu u hu).continuousWithinAt
  have hda (u : ℝ) (hu : u ∈ interior (Icc (0:ℝ) 1)) : HasDerivAt f (d u) u :=
    (hdu u (interior_subset hu)).hasDerivAt (mem_interior_iff_mem_nhds.mp hu)
  have hdiff : DifferentiableOn ℝ f (interior (Icc (0:ℝ) 1)) :=
    fun u hu => (hda u hu).differentiableAt.differentiableWithinAt
  have hbound (u : ℝ) (hu : u ∈ interior (Icc (0:ℝ) 1)) : deriv f u ≤ B := by
    rw [(hda u hu).deriv]
    calc
      _ ≤ beta q * ((C/delta q)*SFLean.Full.Contrib.SUPT.density a.q*a.A.card*
          finiteEta a.k q a.E a.lam a.nstar) :=
        mul_le_mul_of_nonneg_left (hexpect J hJ u (interior_subset hu))
          (inv_pos.mpr a.q.T.property).le
      _ = _ := by dsimp [B]; ring
  have hlog := (convex_Icc (0:ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    hdc hdiff hbound 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hWzero : boundedField q.geometry (fun _ => 0) := by
    refine ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    cases q.geometry <;> simp
  have hZ0 := hthermal.1 J hJ (fun _ => 0) hWzero
  have hZ1 := hthermal.1 J hJ (field a) hW
  have hp0 := ENNReal.toReal_pos hZ0.1.ne' hZ0.2.ne
  have hp1 := ENNReal.toReal_pos hZ1.1.ne' hZ1.2.ne
  have hl : Real.log (fieldPartition q J (field a)).toReal ≤
      B+Real.log (fieldPartition q J (fun _ => 0)).toReal := by
    simp only [f, one_mul, zero_mul, sub_zero, mul_one] at hlog
    linarith
  have he : (fieldPartition q J (field a)).toReal ≤
      Real.exp B*(fieldPartition q J (fun _ => 0)).toReal := by
    calc
      _ = Real.exp (Real.log (fieldPartition q J (field a)).toReal) := (Real.exp_log hp1).symm
      _ ≤ Real.exp (B+Real.log (fieldPartition q J (fun _ => 0)).toReal) :=
        Real.exp_le_exp.mpr hl
      _ = _ := by rw [Real.exp_add, Real.exp_log hp0]
  rw [← SFLean.Full.Fix2.THM2.fieldPartition_zero q J]
  apply (ENNReal.toReal_le_toReal hZ1.2.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ0.2.ne)).mp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using he

end SFLean.Full.W.AMM
