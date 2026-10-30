module

public import SFLean.W.ARW055.Coarse
public import SFLean.W.ARW055.Increment
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.ARW055
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem headIndex_mono {l m : ℕ} (h : l ≤ m) {j : Index} (hj : headIndex l j) :
    headIndex m j := by
  cases j with
  | inl u => trivial
  | inr p => exact lt_of_lt_of_le hj h

theorem continuous_headCoordinates (m : ℕ) : Continuous (headCoordinates m) := by
  unfold headCoordinates
  fun_prop

theorem headExtension_restrict {l m : ℕ} (h : l ≤ m) (ξ : Noise3) :
    headCoordinates l (headExtension m (headCoordinates m ξ)) = headCoordinates l ξ := by
  funext p
  unfold headCoordinates headExtension
  rw [dite_eq_left (headIndex_mono h p.2.property)]

theorem headExtension_detail {l m : ℕ} (h : l < m) (ξ : Noise3) (k : Fin (2^l)) :
    coefficient (headExtension m (headCoordinates m ξ)) (.inr ⟨l,k⟩) =
      coefficient ξ (.inr ⟨l,k⟩) := by
  ext i
  simp [coefficient, headExtension, headCoordinates, headIndex, h]

theorem continuous_cross3 : Continuous (fun p : R3 × R3 => cross3 p.1 p.2) := by
  unfold cross3 crossProduct
  fun_prop

def headIncrement (l m : ℕ) (F : (Head l → ℝ) → (Fin (2^l) → R3))
    (z : Head m → ℝ) : R3 :=
  (amplitude l/2) • ∑ k : Fin (2^l),
    cross3 (coefficient (headExtension m z) (.inr ⟨l,k⟩))
      (F (headCoordinates l (headExtension m z)) k)

theorem measurable_headIncrement (l m : ℕ)
    (F : (Head l → ℝ) → (Fin (2^l) → R3)) (hF : Measurable F) :
    Measurable (headIncrement l m F) := by
  have he := (continuous_headExtension m).measurable
  have hh := (continuous_headCoordinates l).measurable.comp he
  have hf := hF.comp hh
  unfold headIncrement
  refine (Finset.measurable_sum Finset.univ (fun k hk => ?_)).const_smul (amplitude l / 2)
  have hc := (by unfold coefficient; fun_prop :
    Continuous (fun ξ : Noise3 => coefficient ξ (.inr ⟨l,k⟩))).measurable.comp he
  have hv := (measurable_pi_apply k).comp hf
  exact continuous_cross3.measurable.comp (hc.prodMk hv)

theorem IncrementOrthogonalityStatement_holds : IncrementOrthogonalityStatement := by
  intro hhead hmom hblocks hcoarse hgrid hinc hmid hseries hidentity hchord l m hlm i j
  obtain ⟨F, hF, hFeq⟩ := hcoarse hgrid hseries l
  let g : (Head m → ℝ) → ℝ := fun z => headIncrement l m F z i
  have hg : Measurable g := by
    exact (by fun_prop : Continuous (fun v : R3 => v i)).measurable.comp
      (measurable_headIncrement l m F hF)
  have hgeq : (fun ξ => g (headCoordinates m ξ)) =ᵐ[noise3Law]
      (fun ξ => areaIncrement l 0 (seriesPath ξ) i) := by
    filter_upwards [hFeq, hinc hmid hseries hidentity] with ξ hξ hformula
    change headIncrement l m F (headCoordinates m ξ) i = _
    rw [hformula.2 l]
    unfold headIncrement
    rw [headExtension_restrict hlm.le, ← hξ]
    simp_rw [headExtension_detail hlm]
  have hgm : MemLp (fun ξ => g (headCoordinates m ξ)) 2 noise3Law := by
    have hv := (hmom hblocks hcoarse hgrid hinc hmid hseries hidentity hchord l).1
    exact (hv.eval_piLp i).ae_eq hgeq.symm
  obtain ⟨hint, hzero⟩ :=
    hhead hmom hchord hblocks hcoarse hgrid hinc hmid hseries hidentity m g hg hgm j
  have heq : (fun ξ => areaIncrement m 0 (seriesPath ξ) j * g (headCoordinates m ξ))
      =ᵐ[noise3Law] (fun ξ => areaIncrement l 0 (seriesPath ξ) i *
        areaIncrement m 0 (seriesPath ξ) j) := by
    filter_upwards [hgeq] with ξ hξ
    rw [hξ, mul_comm]
  exact ⟨hint.congr heq, (integral_congr_ae heq).symm.trans hzero⟩

end SFLean.Full.W.ARW055
