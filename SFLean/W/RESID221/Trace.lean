module

public import SFLean.W.RESID221.Spectral
public import SFLean.W.RESID221.Empty

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID221
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID221

theorem splitKernel_permutation_measurable {g : Geometry} (h : HeatKernelData g)
    (hpos : KernelPositivityStatement g h) (r : ℝ) (hr : 0 < r)
    (j : ℕ) (W : Point → ℝ) (hW : boundedField W) (t : ℝ) (ht : 0 < t)
    (π : Equiv.Perm (Fin j)) :
    Measurable (fun X : Config j => splitKernel g h r j W t X (fun i => X (π i))) := by
  let : SFinite (configLaw g j) := configLaw_sFinite g j
  have hm := (hpos r j W (t/2) hr hW (half_pos ht)).1
  have hperm : Measurable (fun X : Config j => fun i => X (π i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (π i)
  have hm' : Measurable (fun Z : Config j × Config j =>
      h.labelled r j W (t/2) Z.2 (fun i => Z.1 (π i))) :=
    hm.comp (measurable_snd.prodMk (hperm.comp measurable_fst))
  exact (hm.mul hm').stronglyMeasurable.integral_prod_right'.measurable

/-- Integrating the local factorization gives exactly the specified permutation trace. -/
theorem permutationTrace_eq_boseSquare
    (hfactor : PermutationHalfSquareStatement)
    (p : Parameters) (hp : parametersValid p) (h : HeatKernelData p.geometry)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    (hpos : KernelPositivityStatement p.geometry h)
    (j : ℕ) (hj : 2 ≤ j) (W : Point → ℝ) (hW : boundedField W) :
    Contrib.DEDUP12.permutationTrace p h j W =
      ∫⁻ X, ∫⁻ Y,
        ENNReal.ofReal (‖boseKernel p.geometry h (radius p) j W (p.T⁻¹/2) X Y‖ ^ 2)
        ∂configLaw p.geometry j ∂configLaw p.geometry j := by
  have hrpos : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have ht : 0 < p.T⁻¹ := inv_pos.mpr hp.2.2.2.1
  have hmeas (π : Equiv.Perm (Fin j)) :
      Measurable (fun X : Config j => ENNReal.ofReal
        (splitKernel p.geometry h (radius p) j W p.T⁻¹ X (fun i => X (π i)))) :=
    (splitKernel_permutation_measurable h hpos (radius p) hrpos j W hW p.T⁻¹ ht π).ennreal_ofReal
  calc
    _ = ∫⁻ X : Config j, ENNReal.ofReal ((Nat.factorial j : ℝ)⁻¹) *
        ∑ π : Equiv.Perm (Fin j), ENNReal.ofReal
          (splitKernel p.geometry h (radius p) j W p.T⁻¹ X (fun i => X (π i)))
          ∂configLaw p.geometry j := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum Finset.univ (fun π _ => hmeas π)]
      rfl
    _ = _ := lintegral_congr_ae
      ((hfactor p.geometry hp.1 h hres hpos (radius p) j W p.T⁻¹ hrpos hj hW ht).mono
        fun _ hX => hX.2)

/-- The original leaf follows once the three local kernel obligations are proved. -/
theorem SymmetricMinmaxTraceStatement_of_residuals
    (hrows : BoseRowRegularityStatement)
    (haction : BoseRowEigenvectorStatement)
    (hfactor : PermutationHalfSquareStatement) :
    SFLean.Full.Contrib.DEDUP12.SymmetricMinmaxTraceStatement := by
  intro _htr p hp h hres hpos n hn W hW
  rw [permutationTrace_eq_boseSquare hfactor p hp h hres hpos (n+1) (by omega) W hW]
  exact (boseSquare_eq_partition hrows haction p hp h hres hpos (n+1) (by omega) W hW).symm

end SFLean.Full.W.RESID221
