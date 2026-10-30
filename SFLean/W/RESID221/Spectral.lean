module

public import SFLean.Full.Contrib.RESID221.HalfRows
public import SFLean.W.RESID221.Parseval
public import SFLean.W.DEDUP12.Spectral
public import SFLean.W.DEDUP01.Basis
public import SFLean.W.THW018.ScalarCore
public import SFLean.W.ARM24.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID221
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID221

theorem configLaw_sFinite (g : Geometry) (j : ℕ) : SFinite (configLaw g j) := by
  cases g <;> dsimp [configLaw, pointLaw, euclideanLaw, realLaw] <;> infer_instance

/-- Read the Bose partition from an ordered complete weak eigenfamily. -/
theorem partition_of_eigenbasis {p : Parameters} (hp : parametersValid p)
    {j : ℕ} (hj : 0 < j) {W : Point → ℝ} (hW : boundedField W)
    {a : ℕ → ℝ} {v : ℕ → Jet p.geometry j}
    (hon : Orthonormal ℂ (fun k => (v k).1))
    (hc : closure (Submodule.span ℂ (range (fun k => (v k).1)) :
      Set (Scalar p.geometry j)) = scalarCarrier p.geometry (radius p) j true)
    (ha : Monotone a)
    (he : ∀ k, weakEigenvector p.geometry (radius p) j W (a k) (v k)) :
    partition p j W = ∑' k, ENNReal.ofReal (Real.exp (-a k / p.T)) := by
  have hlevel (k : ℕ) : spectralLevel p.geometry (radius p) j W k = (a k : EReal) := by
    apply DEDUP12.field_ordered_weak_minmax
      (THW005.domainSubmodule p.geometry (radius p) j univ true) ?_ hW hon ?_ ha he k
    · intro u hu v hv huv
      exact THW021.ScalarInjectivityStatement_holds p.geometry hp.1
        (radius p) j univ true u v hu hv huv
    · intro u hu
      rw [hc]
      exact subset_closure ⟨u, hu, rfl⟩
  rw [partition, ite_eq_right (Nat.ne_of_gt hj)]
  apply tsum_congr
  intro k
  simp only [hlevel, heatWeight, EReal.coe_ne_top, EReal.coe_ne_bot,
    ↓reduceIte, EReal.toReal_coe]

theorem half_heat_weight_square (T a : ℝ) (hT : 0 < T) :
    ‖(Real.exp (-(T⁻¹ / 2) * a) : ℂ)‖ ^ 2 = Real.exp (-a / T) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    pow_two, ← Real.exp_add]
  congr 1
  field_simp [hT.ne']
  ring

theorem scalarCarrier_zero_of_empty {g : Geometry} {r : ℝ} {j : ℕ}
    (hempty : ¬ nonzeroSector g r j) (f : Scalar g j)
    (hf : f ∈ scalarCarrier g r j true) : f = 0 := by
  apply closure_minimal (t := {f : Scalar g j | f = 0}) ?_
    (isClosed_eq continuous_id continuous_const) hf
  rintro _ ⟨u, hu, rfl⟩
  exact congrArg Prod.fst (ARM24.domain_zero_of_empty hempty hu)

/-- The spectral side closes from row regularity and the weak-eigenvector action. -/
theorem boseSquare_eq_partition
    (hrows : BoseRowRegularityStatement) (haction : BoseRowEigenvectorStatement)
    (p : Parameters) (hp : parametersValid p) (h : HeatKernelData p.geometry)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    (hpos : KernelPositivityStatement p.geometry h)
    (j : ℕ) (hj : 2 ≤ j) (W : Point → ℝ) (hW : boundedField W) :
    (∫⁻ X, ∫⁻ Y,
      ENNReal.ofReal (‖boseKernel p.geometry h (radius p) j W (p.T⁻¹/2) X Y‖ ^ 2)
      ∂configLaw p.geometry j ∂configLaw p.geometry j) = partition p j W := by
  let : SFinite (configLaw p.geometry j) := configLaw_sFinite p.geometry j
  have hrpos : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have ht : 0 < p.T⁻¹ / 2 := half_pos (inv_pos.mpr hp.2.2.2.1)
  let S := THW018.carrierSubmodule p.geometry (radius p) j true
  have hmem (f : Scalar p.geometry j) : f ∈ S ↔
      f ∈ scalarCarrier p.geometry (radius p) j true :=
    THW018.mem_carrierSubmodule _ _ _ _ f
  have hr : ∀ᵐ X ∂configLaw p.geometry j,
      ∃ hx : MemLp (boseKernel p.geometry h (radius p) j W (p.T⁻¹/2) X)
          2 (configLaw p.geometry j),
        hx.toLp (boseKernel p.geometry h (radius p) j W (p.T⁻¹/2) X) ∈ S := by
    filter_upwards [hrows p.geometry hp.1 h hres hpos (radius p) j W
      (p.T⁻¹/2) hrpos hj hW ht] with X hX
    obtain ⟨hx, hm⟩ := hX
    exact ⟨hx, (hmem _).mpr hm⟩
  by_cases hne : nonzeroSector p.geometry (radius p) j
  · obtain ⟨d, hd⟩ := DEDUP01.WeakBasisStatement_holds p hp.1
    obtain ⟨ha, _, hon, hc, he⟩ := hd j (by omega) hne W hW
    let : IsClosed (S : Set (Scalar p.geometry j)) :=
      Submodule.isClosed_topologicalClosure _
    let : CompleteSpace S := inferInstance
    have hspan : (Submodule.span ℂ (range (fun k => (d.vector j W k).1))).topologicalClosure = S := by
      apply SetLike.coe_injective
      rw [Submodule.topologicalClosure_coe, hc]
      exact Set.ext fun f => (hmem f).symm
    obtain ⟨b, hb⟩ := Contrib.CC01.HalfTrace.carrier_basis S _ hon hspan
    have hcoeff (k : ℕ) : ∀ᵐ X ∂configLaw p.geometry j,
        ∀ hx : MemLp (boseKernel p.geometry h (radius p) j W (p.T⁻¹/2) X)
            2 (configLaw p.geometry j),
          inner ℂ (hx.toLp (boseKernel p.geometry h (radius p) j W (p.T⁻¹/2) X))
              (b k : Scalar p.geometry j) =
            (Real.exp (-(p.T⁻¹/2) * d.value j W k) : ℂ) *
              (b k : Scalar p.geometry j) X := by
      simpa only [hb] using haction p.geometry hp.1 h hres hpos (radius p) j W
        (p.T⁻¹/2) hrpos hj hW ht (d.value j W k) (d.vector j W k) (he k)
    rw [kernelTrace_ae (configLaw p.geometry j) S b _ _ hr hcoeff,
      partition_of_eigenbasis hp (by omega) hW hon hc ha he]
    exact tsum_congr fun k => congrArg ENNReal.ofReal
      (half_heat_weight_square _ _ hp.2.2.2.1)
  · rw [kernelSquare_zero_of_carrier_zero (configLaw p.geometry j) S
      (fun f hf => scalarCarrier_zero_of_empty hne f ((hmem f).mp hf)) _ hr,
      ARM24.partition_zero_of_empty p (by omega) hne W]

end SFLean.Full.W.RESID221
