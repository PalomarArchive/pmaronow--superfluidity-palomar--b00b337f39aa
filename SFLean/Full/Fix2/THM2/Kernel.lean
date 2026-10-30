module

public import SFLean.Full.Fix2.THM2.Free

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Fix2.THM2
open SFLean.Full.Thermal.Slab SFLean.Full.Defs.Paths

def BinGeometryStatementV2 (j : KernelJob) : Prop :=
  geometricRanges j.q.geometry → latticeSet j.q.geometry j.A → BinGeometryStatement j
def NeighborhoodCoverStatementV2 (j : KernelJob) : Prop :=
  geometricRanges j.q.geometry → latticeSet j.q.geometry j.A → j.A.Nonempty →
    NeighborhoodCoverStatement j

/-- Increasing C and the time-dependent budgets, or decreasing c, is permitted. -/
def kernelEstimateSelection (s : Spatial) (P : KernelConstants → Prop) : Prop :=
  spatialRanges s → regularityBudget s →
  ∃ Cmin cmax : ℝ, 0 < Cmin ∧ 0 < cmax ∧ ∃ Cr D0 : ℝ → ℝ,
    (∀ t, 0 < t → 0 < Cr t) ∧
    ∀ k : KernelConstants, kernelConstantsValid k → Cmin ≤ k.C → k.c ≤ cmax →
      (∀ t, 0 < t → Cr t ≤ k.Cirregular t) →
      (∀ t, 0 < t → D0 t ≤ k.floor t) → P k

def MarkWeightStatementV2 (s : Spatial) (k : KernelConstants) (j : KernelJob) : Prop :=
  (200000 : ℝ)^2 ≤ k.C → kernelJobValid s k j → BinGeometryStatementV2 j →
    MarkWeightStatement s k j
def ThreeKernelBoundsStatementV2 (s : Spatial) : Prop :=
  kernelEstimateSelection s (fun k => ∀ j, kernelJobValid s k j →
    ThreeKernelBoundsStatement s k j)
def LocalizedInterpolationStatementV2 (s : Spatial) : Prop :=
  kernelEstimateSelection s (fun k => ∀ j, kernelJobValid s k j →
    LocalizedInterpolationStatement s k j)
def MarkWeightSupplyStatementV2 (s : Spatial) (k : KernelConstants) : Prop :=
  (200000 : ℝ)^2 ≤ k.C → (∀ j, BinGeometryStatementV2 j) →
    MarkWeightSupplyStatement s k
def LocalizedKernelSupplyStatementV2 (s : Spatial) : Prop :=
  kernelEstimateSelection s (LocalizedKernelSupplyStatement s)
def TubeLowerStatementV2 (s : Spatial) : Prop :=
  spatialRanges s → regularityBudget s → ∃ Ctube : ℝ, 0 < Ctube ∧
    ∀ k j, Ctube ≤ k.C → kernelJobValid s k j → TubeLowerStatement s k j

theorem exp_sub_one_bound (x : ℝ) : Real.exp x-1 ≤ x*Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add] at h
  simp only [neg_add_cancel, Real.exp_zero] at h
  nlinarith

theorem markingScalarV2 (k : KernelConstants) (hC : (200000 : ℝ)^2 ≤ k.C)
    (lam : ℝ) (hlam : 0 ≤ lam) (n v : ℕ) (hv : v ≤ 200000*(n+1)) :
    Real.exp (lam*v)-1 ≤ markFactor k lam n := by
  have hC0 : 0 ≤ k.C := le_trans (sq_nonneg _) hC
  have hsqrt : (200000 : ℝ) ≤ Real.sqrt k.C :=
    (Real.le_sqrt (by norm_num) hC0).mpr hC
  have hlarge : (200000 : ℝ) ≤ k.C := by nlinarith
  have hv' : (v : ℝ) ≤ 200000*((n:ℝ)+1) := by exact_mod_cast hv
  have hcoef : lam*v ≤ Real.sqrt k.C*lam*((n:ℝ)+1) := by
    calc
      _ ≤ lam*(200000*((n:ℝ)+1)) := mul_le_mul_of_nonneg_left hv' hlam
      _ ≤ _ := by nlinarith [mul_nonneg hlam (show 0 ≤ (n:ℝ)+1 by positivity)]
  have hexp : lam*v ≤ k.C*lam*((n:ℝ)+1) := by
    calc
      _ ≤ lam*(200000*((n:ℝ)+1)) := mul_le_mul_of_nonneg_left hv' hlam
      _ ≤ _ := by nlinarith [mul_nonneg hlam (show 0 ≤ (n:ℝ)+1 by positivity)]
  exact (exp_sub_one_bound _).trans
    (mul_le_mul hcoef (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity))

theorem markWeightV2 (s : Spatial) (k : KernelConstants) (j : KernelJob) :
    MarkWeightStatementV2 s k j := by
  intro hC hj hbin
  have hb := hbin hj.1.1 hj.2.2.2.2.2.1
  let B : Set (Path 1) := {w | pathEvent s j.q j.E (particle w 0) ∧
    exitCount (particle w 0) = j.n ∧ 0 < visitsTo j.q.geometry j.A (particle w 0)}
  unfold MarkWeightStatement markedKernel unmarkedKernel
  apply le_trans (lintegral_mono (g := B.indicator (fun _ => ENNReal.ofReal (markFactor k j.lam j.n))) ?_)
    (lintegral_indicator_const_le B _)
  intro w
  by_cases he : pathEvent s j.q j.E (particle w 0) ∧ exitCount (particle w 0) = j.n
  · by_cases hv : 0 < visitsTo j.q.geometry j.A (particle w 0)
    · simp only [he, ite_true, mul_one, B, mem_ofPred_eq, hv,
        and_self, Set.indicator_of_mem]
      exact ENNReal.ofReal_le_ofReal
        (markingScalarV2 k hC j.lam hj.2.2.2.2.2.2.le j.n _ (hb _ he.2).1)
    · have hz : visitsTo j.q.geometry j.A (particle w 0) = 0 := Nat.eq_zero_of_not_pos hv
      simp [he, hz]
  · simp [he]

theorem markWeightSupplyV2 (s : Spatial) (k : KernelConstants) :
    MarkWeightSupplyStatementV2 s k := by
  intro hC hbin j hj
  exact markWeightV2 s k j hC hj (hbin j)

theorem localizedSupplyV2 (s : Spatial) (h : LocalizedInterpolationStatementV2 s) :
    LocalizedKernelSupplyStatementV2 s := h

theorem markedKernel_at_selected_estimateV2 (s : Spatial) (k : KernelConstants) (j : KernelJob)
    (hC : (200000 : ℝ)^2 ≤ k.C) (hj : kernelJobValid s k j)
    (hbin : BinGeometryStatementV2 j) (hi : LocalizedInterpolationStatement s k j) :
    MarkedKernelAtStatement s k j :=
  markedKernel_assembly s k j (le_trans (sq_nonneg _) hC) hj.2.2.2.2.2.2.le
    (markWeightV2 s k j hC hj hbin) hi

theorem markedKernel_at_selected_suppliesV2 (s : Spatial) (k : KernelConstants)
    (hC : (200000 : ℝ)^2 ≤ k.C) (hw : MarkWeightSupplyStatementV2 s k)
    (hbin : ∀ j, BinGeometryStatementV2 j) (hi : LocalizedKernelSupplyStatement s k) :
    MarkedKernelStatement s k := by
  apply markedKernel_from_supplies s k (by nlinarith) (hw hC hbin) hi

/-- Select the removal coefficient before supplying the gap base to this theorem. -/
theorem selectKernelV2 (s : Spatial) (hs : spatialRanges s) (hr : regularityBudget s)
    (m0 : ℝ) (hm : 2 ≤ m0) (hlocal : LocalizedKernelSupplyStatementV2 s)
    (hbin : ∀ j, BinGeometryStatementV2 j) :
    ∃ k : KernelConstants, kernelConstantsValid k ∧ k.m0 = m0 ∧
      (200000 : ℝ)^2 ≤ k.C ∧ MarkedKernelStatement s k := by
  obtain ⟨Cmin, cmax, hCmin, hcmax, Cr, D0, hCr, h⟩ := hlocal hs hr
  let k : KernelConstants := ⟨max Cmin ((200000:ℝ)^2), cmax, Cr, D0, m0⟩
  have hk : kernelConstantsValid k := by
    dsimp [kernelConstantsValid, k]
    exact ⟨lt_of_lt_of_le hCmin (le_max_left _ _), hcmax, hm, hCr⟩
  have hC : (200000 : ℝ)^2 ≤ k.C := le_max_right _ _
  have hl : LocalizedKernelSupplyStatement s k :=
    h k hk (le_max_left _ _) le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  exact ⟨k, hk, rfl, hC,
    markedKernel_at_selected_suppliesV2 s k hC (markWeightSupplyV2 s k) hbin hl⟩

theorem markedKernel_from_suppliesV2 (s : Spatial) (hs : spatialRanges s)
    (hr : regularityBudget s) (m0 : ℝ) (hm : 2 ≤ m0)
    (hi : LocalizedKernelSupplyStatementV2 s) (hbin : ∀ j, BinGeometryStatementV2 j) :
    ∃ k : KernelConstants, kernelConstantsValid k ∧ k.m0 = m0 ∧
      (200000 : ℝ)^2 ≤ k.C ∧ MarkedKernelStatement s k :=
  selectKernelV2 s hs hr m0 hm hi hbin

theorem markedKernel_assemblyV2 (s : Spatial) (hs : spatialRanges s)
    (hr : regularityBudget s) (m0 : ℝ) (hm : 2 ≤ m0)
    (hi : LocalizedInterpolationStatementV2 s) (hbin : ∀ j, BinGeometryStatementV2 j) :
    ∃ k : KernelConstants, kernelConstantsValid k ∧ k.m0 = m0 ∧
      (200000 : ℝ)^2 ≤ k.C ∧ MarkedKernelStatement s k :=
  selectKernelV2 s hs hr m0 hm (localizedSupplyV2 s hi) hbin

end SFLean.Full.Fix2.THM2
