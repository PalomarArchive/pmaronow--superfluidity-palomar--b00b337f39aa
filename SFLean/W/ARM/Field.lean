module

public import SFLean.Full.Contrib.ARM.Dict

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.ARM
open SFLean.Full.Contrib.ARM SFLean.Full.Contrib.SUPT

theorem timeLaw_mass : SFLean.Full.Thermal.Slab.timeLaw univ = 1 := by
  have h : parallelepiped (Module.Basis.singleton Unit ℝ) = Icc (0 : ℝ) 1 := by
    rw [parallelepiped_basis_eq]
    ext x
    simp
  simpa only [SFLean.Full.Thermal.Slab.timeLaw, Measure.restrict_apply_univ, ← h] using
    (Module.Basis.singleton Unit ℝ).addHaar_self

theorem timePotential_bounds {j : ℕ} (W : SFLean.Full.Defs.Paths.R3 → ℝ)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (x : SFLean.Full.Thermal.Slab.Path j) :
    0 ≤ SFLean.Full.Thermal.Slab.timePotential W x ∧
      SFLean.Full.Thermal.Slab.timePotential W x ≤ j := by
  let : IsProbabilityMeasure SFLean.Full.Thermal.Slab.timeLaw := ⟨timeLaw_mass⟩
  unfold SFLean.Full.Thermal.Slab.timePotential
  split
  · rename_i hi
    refine ⟨integral_nonneg (fun u => Finset.sum_nonneg (fun i _ => (hW _).1)), ?_⟩
    calc
      _ ≤ ∫ _u : ℝ, (j : ℝ) ∂SFLean.Full.Thermal.Slab.timeLaw :=
        integral_mono hi (integrable_const _) (fun u => by
          calc
            _ ≤ ∑ _i : Fin j, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hW _).2)
            _ = j := by simp)
      _ = j := by simp
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩

theorem FieldWeightComparisonStatement_holds :
    SFLean.Full.Contrib.ARM.FieldWeightComparisonStatement := by
  intro q _hp j W hW
  let g := (native q).geometry
  let r := SFLean.Full.Thermal.Slab.radius (native q)
  let u := SFLean.Full.Thermal.Slab.beta (native q)
  have hu : 0 ≤ u := (inv_pos.mpr q.T.property).le
  have hk (X Y : SFLean.Full.Defs.Paths.Start j) :
      SFLean.Full.Thermal.Slab.labelledKernel g j r u X Y ≤
        SFLean.Full.Thermal.Slab.fieldKernel g j r u W X Y ∧
      SFLean.Full.Thermal.Slab.fieldKernel g j r u W X Y ≤
        ENNReal.ofReal (Real.exp (u*(j : ℝ))) *
          SFLean.Full.Thermal.Slab.labelledKernel g j r u X Y := by
    have hl (x : SFLean.Full.Thermal.Slab.Path j) := timePotential_bounds W hW.2.1 x
    constructor
    · unfold SFLean.Full.Thermal.Slab.labelledKernel SFLean.Full.Thermal.Slab.fieldKernel
      calc
        _ = ∫⁻ _x in SFLean.Full.Thermal.Slab.survival g j r, (1 : ℝ≥0∞)
            ∂SFLean.Full.Thermal.Slab.freeBridge g j u X Y := by simp
        _ ≤ _ := lintegral_mono (fun x => by
          simpa only [ENNReal.ofReal_one] using
            ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hu (hl x).1)))
    · unfold SFLean.Full.Thermal.Slab.fieldKernel SFLean.Full.Thermal.Slab.labelledKernel
      calc
        _ ≤ ∫⁻ _x in SFLean.Full.Thermal.Slab.survival g j r,
            ENNReal.ofReal (Real.exp (u*(j : ℝ)))
            ∂SFLean.Full.Thermal.Slab.freeBridge g j u X Y :=
          lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (hl x).2 hu)))
        _ = _ := by simp
  have hz := SFLean.Full.Fix2.THM2.fieldPartition_zero (native q) j
  rw [← hz]
  constructor
  · unfold SFLean.Full.Thermal.Slab.fieldPartition
    apply mul_le_mul_right
    apply lintegral_mono
    intro X
    apply Finset.sum_le_sum
    intro π _
    simpa only [SFLean.Full.Thermal.Slab.fieldKernel,
      SFLean.Full.Thermal.Slab.labelledKernel, Measure.restrict_apply_univ,
      SFLean.Full.Thermal.Slab.timePotential, Finset.sum_const_zero, integral_zero,
      ite_self, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_one] using (hk X _).1
  · unfold SFLean.Full.Thermal.Slab.fieldPartition
    calc
      _ ≤ (j.factorial : ℝ≥0∞)⁻¹ * ∫⁻ X,
          ∑ π : Equiv.Perm (Fin j), ENNReal.ofReal (Real.exp (u*(j : ℝ))) *
            SFLean.Full.Thermal.Slab.labelledKernel g j r u X (fun i => X (π i))
          ∂SFLean.Full.Thermal.Slab.positionLaw g j := by
        apply mul_le_mul_right
        apply lintegral_mono
        intro X
        apply Finset.sum_le_sum
        intro π _
        exact (hk X _).2
      _ = _ := by
        simp_rw [← Finset.mul_sum]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp [SFLean.Full.Thermal.Slab.fieldKernel, SFLean.Full.Thermal.Slab.timePotential,
          SFLean.Full.Thermal.Slab.labelledKernel, SFLean.Full.Thermal.Slab.beta,
          mul_left_comm, g, r, u]
        rfl

end SFLean.Full.W.ARM
