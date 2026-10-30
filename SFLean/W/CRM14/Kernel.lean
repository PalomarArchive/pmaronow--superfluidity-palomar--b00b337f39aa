module

public import SFLean.Full.Contrib.CRM.Kernel
public import SFLean.W.CRM.Permutation
public import SFLean.W.THW018.CarrierBasic
public import SFLean.W.F2SAN006.Support

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CRM14
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CRM

def oldPermute (n : ℕ) (π : Equiv.Perm (Fin n)) (X : Config (n+1)) : Config (n+1) :=
  fun i => X (SFLean.Full.W.ARM.fixZero n π i)

theorem oldPermute_eq_fixNew (n : ℕ) (π : Equiv.Perm (Fin n)) (X : Config (n+1)) :
    oldPermute n π X = fixNewPermutation (n+1) (by omega) π X :=
  (SFLean.Full.W.ARM.fixNew_eq n π X).symm

theorem oldPermute_preserving (g : Geometry) (n : ℕ) (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (oldPermute n π) (configLaw g (n+1)) (configLaw g (n+1)) :=
  SFLean.Full.W.THW018.reindex_measurePreserving g (n+1) _

theorem oldPermute_mul (n : ℕ) (π σ : Equiv.Perm (Fin n)) (X : Config (n+1)) :
    oldPermute n π (oldPermute n σ X) = oldPermute n (σ * π) X := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [oldPermute, SFLean.Full.W.ARM.fixZero_zero]
  · simp [oldPermute, SFLean.Full.W.ARM.fixZero_succ, Equiv.Perm.mul_apply]

theorem oldPermute_one (n : ℕ) (X : Config (n+1)) : oldPermute n 1 X = X := by
  funext i
  change X (SFLean.Full.W.ARM.fixZero n 1 i) = X i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [SFLean.Full.W.ARM.fixZero_zero]
  · simp [SFLean.Full.W.ARM.fixZero_succ]

def nativeKernel (U : Set Point) (r : ℝ) (j : ℕ) (t : ℝ) (X Y : Config j) : ℝ :=
  (zeroKernel (.container U)).labelled r j (fun _ => 0) t X Y

theorem nativeKernel_nonneg (U : Set Point) (r : ℝ) (j : ℕ) (t : ℝ) (X Y : Config j) :
    0 ≤ nativeKernel U r j t X Y := ENNReal.toReal_nonneg

theorem nativeKernel_symm (U : Set Point) (hU : IsOpen U) (r : ℝ) (j : ℕ) (t : ℝ)
    (X Y : Config j) : nativeKernel U r j t X Y = nativeKernel U r j t Y X := by
  exact congrArg ENNReal.toReal (SFLean.Full.W.F2SAN006.labelled_symmetry
    (pathGeometry (.container U)) j r t
    (hU.preimage (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous)
    (SFLean.Full.Contrib.ARM.toStart X) (SFLean.Full.Contrib.ARM.toStart Y))

theorem nativeKernel_permute (U : Set Point) (hU : IsOpen U) (r : ℝ) (j : ℕ) (t : ℝ)
    (π : Equiv.Perm (Fin j)) (X Y : Config j) :
    nativeKernel U r j t (fun i => X (π i)) (fun i => Y (π i)) =
      nativeKernel U r j t X Y := by
  exact congrArg ENNReal.toReal (SFLean.Full.W.F2SAN006.labelled_permute
    (pathGeometry (.container U)) j r t
    (hU.preimage (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous)
    (SFLean.Full.Contrib.ARM.toStart X) (SFLean.Full.Contrib.ARM.toStart Y) π)

def box (U : Set Point) (j : ℕ) : Set (Config j) := Set.pi univ (fun _ => U)

theorem box_measurable (U : Set Point) (hU : IsOpen U) (j : ℕ) :
    MeasurableSet (box U j) := MeasurableSet.univ_pi fun _ => hU.measurableSet

theorem box_finite (U : Set Point) (hU : geometryValid (.container U)) (j : ℕ) :
    configLaw (.container U) j (box U j) ≠ ⊤ := by
  let := SFLean.Full.W.THW018.pointLaw_sigmaFinite (.container U)
  rw [configLaw, box, Measure.pi_pi]
  exact ENNReal.prod_ne_top fun _ _ => hU.1.2.2.2.2

theorem nativeKernel_zero_right (U : Set Point) (r : ℝ) (j : ℕ) (t : ℝ)
    (X Y : Config j) (hY : Y ∉ box U j) : nativeKernel U r j t X Y = 0 := by
  have hout : SFLean.Full.Contrib.ARM.toStart Y ∉ SFLean.Full.Thermal.Slab.allowed
      (pathGeometry (.container U)) j r := by
    intro h
    apply hY
    intro i _
    exact h.1 i
  have h := SFLean.Full.W.F2SAN006.labelled_zero_right
    (pathGeometry (.container U)) j r t
    (SFLean.Full.Contrib.ARM.toStart X) (SFLean.Full.Contrib.ARM.toStart Y) hout
  exact congrArg ENNReal.toReal h

theorem nativeKernel_memLp (hb : NativeKernelBoundsStatement) (U : Set Point)
    (hU : geometryValid (.container U)) (r : ℝ) (j : ℕ) (t : ℝ)
    (hr : 0 < r) (ht : 0 < t) (X : Config j) :
    MemLp (nativeKernel U r j t X) 2 (configLaw (.container U) j) := by
  obtain ⟨_, hm, B, _hB, hbound⟩ := hb U hU r j t hr ht
  have hi : MemLp ((box U j).indicator (fun _ : Config j => B)) 2
      (configLaw (.container U) j) :=
    memLp_indicator_const 2 (box_measurable U hU.1.1 j) B (Or.inr (box_finite U hU j))
  apply hi.mono' (hm.of_uncurry_left.aestronglyMeasurable)
  exact Eventually.of_forall fun Y => by
    change ‖nativeKernel U r j t X Y‖ ≤ (box U j).indicator (fun _ => B) Y
    by_cases hy : Y ∈ box U j
    · rw [Set.indicator_of_mem hy, Real.norm_eq_abs,
        abs_of_nonneg (nativeKernel_nonneg U r j t X Y)]
      exact hbound X Y
    · rw [Set.indicator_of_notMem hy, nativeKernel_zero_right U r j t X Y hy, norm_zero]

def oldKernel (U : Set Point) (r : ℝ) (n : ℕ) (t : ℝ)
    (X Y : Config (n+1)) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
    nativeKernel U r (n+1) t X (oldPermute n π Y)

theorem oldKernel_memLp (hb : NativeKernelBoundsStatement) (U : Set Point)
    (hU : geometryValid (.container U)) (r : ℝ) (n : ℕ) (t : ℝ)
    (hr : 0 < r) (ht : 0 < t) (X : Config (n+1)) :
    MemLp (oldKernel U r n t X) 2 (configLaw (.container U) (n+1)) := by
  apply MemLp.const_mul
  apply memLp_finsetSum
  intro π _
  exact (nativeKernel_memLp hb U hU r (n+1) t hr ht X).comp_measurePreserving
    (oldPermute_preserving (.container U) n π)

theorem oldKernel_action_integrable (hb : NativeKernelBoundsStatement) (U : Set Point)
    (hU : geometryValid (.container U)) (r : ℝ) (n : ℕ) (t : ℝ)
    (hr : 0 < r) (ht : 0 < t) (X : Config (n+1)) (f : Scalar (.container U) (n+1)) :
    Integrable (fun Y => (oldKernel U r n t X Y : ℂ) * f Y)
      (configLaw (.container U) (n+1)) :=
  (oldKernel_memLp hb U hU r n t hr ht X).ofReal.integrable_mul (Lp.memLp f)

def oldRow (hb : NativeKernelBoundsStatement) (U : Set Point)
    (hU : geometryValid (.container U)) (r : ℝ) (n : ℕ) (t : ℝ)
    (hr : 0 < r) (ht : 0 < t) (X : Config (n+1)) : Scalar (.container U) (n+1) :=
  ((oldKernel_memLp hb U hU r n t hr ht X).ofReal).toLp
    (fun Y => (oldKernel U r n t X Y : ℂ))

theorem oldRow_ae (hb : NativeKernelBoundsStatement) (U : Set Point)
    (hU : geometryValid (.container U)) (r : ℝ) (n : ℕ) (t : ℝ)
    (hr : 0 < r) (ht : 0 < t) (X : Config (n+1)) :
    oldRow hb U hU r n t hr ht X =ᵐ[configLaw (.container U) (n+1)]
      fun Y => (oldKernel U r n t X Y : ℂ) := MemLp.coeFn_toLp _

end SFLean.Full.W.CRM14
