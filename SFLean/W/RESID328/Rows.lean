module

public import SFLean.W.RESID328.Support
public import SFLean.Full.Contrib.RESID328.Rows

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID328
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID222
open SFLean.Full.W.RESID222

def rawHalfRow (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (X : Config (n+1)) : Scalar p.geometry (n+1) :=
  if hr : MemLp (fun Y => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) X Y : ℂ))
      2 (configLaw p.geometry (n+1)) then hr.toLp _ else 0

theorem rawHalfRow_ae {p : Parameters} {h : HeatKernelData p.geometry}
    {n : ℕ} {W : Point → ℝ}
    (hr : ∀ᵐ X ∂configLaw p.geometry (n+1),
      MemLp (fun Y => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) X Y : ℂ))
        2 (configLaw p.geometry (n+1))) :
    ∀ᵐ X ∂configLaw p.geometry (n+1),
      (rawHalfRow p h n W X : Config (n+1) → ℂ) =ᵐ[configLaw p.geometry (n+1)]
        fun Y => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) X Y : ℂ) := by
  filter_upwards [hr] with X hX
  simp only [rawHalfRow, dite_eq_left hX]
  exact hX.coeFn_toLp

theorem distinguishedHalfRows_of_memLp {p : Parameters} (hp : parametersValid p)
    {h : HeatKernelData p.geometry}
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    {n : ℕ} {W : Point → ℝ} (hW : boundedField W)
    {E : ℕ → ℝ} {v : ℕ → Jet p.geometry (n+1)}
    (hv : DistinguishedEigenfamily p n W E v)
    (hr : ∀ᵐ X ∂configLaw p.geometry (n+1),
      MemLp (fun Y => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) X Y : ℂ))
        2 (configLaw p.geometry (n+1))) :
    ∃ R : Config (n+1) → Scalar p.geometry (n+1),
      (∀ᵐ X ∂configLaw p.geometry (n+1),
        (R X : Config (n+1) → ℂ) =ᵐ[configLaw p.geometry (n+1)]
          oldLabelHalfKernel p h n W X) ∧
      (∀ᵐ X ∂configLaw p.geometry (n+1),
        R X ∈ distinguishedCarrier p.geometry (radius p) n) ∧
      ∀ k, ∀ᵐ X ∂configLaw p.geometry (n+1),
        inner ℂ (R X) (v k).1 =
          (Real.exp (-(p.T⁻¹/2)*E k) : ℂ) * (v k).1 X := by
  have hrad : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have ht : 0 < p.T⁻¹/2 := div_pos (inv_pos.mpr hp.2.2.2.1) (by norm_num)
  have hraw := rawHalfRow_ae hr
  have hunit : ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1 :=
    ⟨v 0, (hv.2.2.2 0).1.1, hv.1.norm_eq_one 0⟩
  refine ⟨fun X => oldProjection p.geometry n (rawHalfRow p h n W X), ?_, ?_, ?_⟩
  · filter_upwards [hraw] with X hX
    exact oldProjection_row X _ hX
  · filter_upwards [labelled_row_carrier hp.1 hres hrad (Nat.succ_pos _) ht hW hunit
      (rawHalfRow p h n W) hraw] with X hX
    exact oldProjection_carrier hX
  · intro k
    have hact := labelled_row_weak_action hres hrad (Nat.succ_pos _) ht hW
      (rawHalfRow p h n W) hraw (hv.2.2.2 k).1.1 (hv.1.norm_eq_one k)
      (distinguished_weak_labelled hW (hv.2.2.2 k).1 (hv.2.2.2 k).2)
    filter_upwards [hact] with X hX
    rw [oldProjection_inner, oldProjection_eigenvector (hv.2.2.2 k).1]
    exact hX

theorem DistinguishedHalfRowActionStatement_of_residuals
    (hr : SFLean.Full.Contrib.RESID328.LabelledHalfRowMemLpStatement) :
    SFLean.Full.Contrib.RESID222.DistinguishedHalfRowActionStatement := by
  intro htr p hp h hres hpos n hn W hW E v hv
  apply distinguishedHalfRows_of_memLp hp hres hW hv
  exact hr htr p hp h hres hpos n hn W hW
    ⟨v 0, (hv.2.2.2 0).1.1, hv.1.norm_eq_one 0⟩

end SFLean.Full.W.RESID328
