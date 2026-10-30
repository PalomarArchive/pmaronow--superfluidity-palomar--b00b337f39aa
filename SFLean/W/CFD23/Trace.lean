module

public import SFLean.W.CFD23.Spectrum
public import SFLean.W.CFD23.Kernel
public import SFLean.Full.Contrib.CFD23.Residuals
public import SFLean.W.CC01.OldLabel.Parseval

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD23
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib
open SFLean.Full.Contrib.CFD23

theorem halfWeight_square (a T : ℝ) (_hT : 0 < T) :
    ENNReal.ofReal (Real.exp (-a/(2*T)) ^ 2) =
      ENNReal.ofReal (Real.exp (-a/T)) := by
  rw [pow_two, ← Real.exp_add]
  congr 2
  ring

/-- Parseval and Tonelli identify both minmax sums once the rows are bound. -/
theorem projected_trace (hrows : ProjectedRowsStatement)
    (hcoeff : ProjectedCoefficientsStatement) (hconv : ProjectedConvolutionStatement)
    (hfk : BHYP.FeynmanKacStatement) (hcore : CFD.ContainerCoreStatement)
    (q : SUPC.Job) (hp : parametersValid (CFD.energy q)) (n : ℕ) (hn : 1 ≤ n)
    (hne : nonzeroSector (CFD.energy q).geometry (radius (CFD.energy q)) (n+1))
    (b : Bool) (W : Point → ℝ) (hW : boundedField W) :
    projectedPartition (CFD.energy q) n b W =
      ∫⁻ X, projectedDiagonal (CFD.energy q) (containerFieldKernel q) n W b X
        ∂configLaw (CFD.energy q).geometry (n+1) := by
  obtain ⟨a, v, hv⟩ := projected_spectrum _ hp.1 _ n b hne W hW
  let S := projectedCarrier (CFD.energy q).geometry (radius (CFD.energy q)) n b
  let : IsClosed (S : Set (Scalar (CFD.energy q).geometry (n+1))) :=
    Submodule.isClosed_topologicalClosure _
  let : CompleteSpace S := inferInstance
  have hs : (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure = S :=
    SetLike.coe_injective hv.2.2.2.1
  obtain ⟨e, he⟩ := CC01.HalfTrace.carrier_basis S (fun k => (v k).1) hv.2.2.1 hs
  obtain ⟨hLp, hmem⟩ := hrows q hp n hn hne b W hW
  have hc := hcoeff hfk hcore q hp n hn hne b W hW a v hv hLp
  have ht := SFLean.Full.W.CC01.OldLabel.row_norm_trace
    (configLaw (CFD.energy q).geometry (n+1)) S e
    (projectedRow (CFD.energy q) (containerFieldKernel q) n W b)
    (fun k => Real.exp (-a k/(2*(CFD.energy q).T))) hmem
    (fun k => by simpa only [he] using hc k)
  rw [projectedPartition_eq_heat hp.2.2.2.1 hW hv]
  calc
    (∑' k, ENNReal.ofReal (Real.exp (-a k/(CFD.energy q).T))) =
        ∑' k, ENNReal.ofReal (Real.exp (-a k/(2*(CFD.energy q).T)) ^ 2) :=
      tsum_congr fun k => (halfWeight_square _ _ hp.2.2.2.1).symm
    _ = ∫⁻ X, ENNReal.ofReal
        (‖projectedRow (CFD.energy q) (containerFieldKernel q) n W b X‖ ^ 2)
          ∂configLaw (CFD.energy q).geometry (n+1) := ht.symm
    _ = _ := (lintegral_congr_ae (hconv q hp n hn hne b W hW hLp)).symm

/-- Retaining the subgroup fixing coordinate zero costs one particle factor. -/
theorem projectedDiagonal_le (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (X : Config (n+1)) :
    projectedDiagonal p h n W false X ≤
      ((n+1 : ℕ) : ℝ≥0∞) * projectedDiagonal p h n W true X := by
  let F : Equiv.Perm (Fin (n+1)) → ℝ≥0∞ := fun π =>
    ENNReal.ofReal (splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X
      (fun i => X (π i)))
  have hinj : Function.Injective (SFLean.Full.W.ARM.fixZero n) :=
    Equiv.Perm.viaEmbeddingHom_injective (Fin.succEmb n)
  have hsum : ∑ π : Equiv.Perm (Fin n), F (SFLean.Full.W.ARM.fixZero n π) ≤
      ∑ π, F π := by
    calc
      _ = ∑ π ∈ Finset.univ.image (SFLean.Full.W.ARM.fixZero n), F π :=
        (Finset.sum_image hinj.injOn).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => bot_le)
  have hfacR : ((n+1 : ℕ) : ℝ) * (Nat.factorial (n+1) : ℝ)⁻¹ =
      (Nat.factorial n : ℝ)⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have hfac : ((n+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((Nat.factorial (n+1) : ℝ)⁻¹) =
      ENNReal.ofReal ((Nat.factorial n : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hfacR]
  change ENNReal.ofReal ((Nat.factorial n : ℝ)⁻¹) * _ ≤
    ((n+1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((Nat.factorial (n+1) : ℝ)⁻¹) * _)
  rw [← mul_assoc, hfac]
  exact mul_le_mul_right hsum _

theorem PositivePermutationStatement_of_residuals
    (hrows : ProjectedRowsStatement) (hcoeff : ProjectedCoefficientsStatement)
    (hconv : ProjectedConvolutionStatement) : CFD.PositivePermutationStatement := by
  intro hfk hcore q hp j W f hj hW
  by_cases hj1 : j = 1
  · subst j
    exact SFLean.Full.W.DEDUP12.positivePermutation_one _ W f
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hn : 1 ≤ n := by omega
  change projectedPartition (CFD.energy q) n false W ≤
    ((n+1 : ℕ) : ℝ≥0∞) * projectedPartition (CFD.energy q) n true W
  by_cases hne : nonzeroSector (CFD.energy q).geometry (radius (CFD.energy q)) (n+1)
  · rw [projected_trace hrows hcoeff hconv hfk hcore q hp n hn hne false W hW,
      projected_trace hrows hcoeff hconv hfk hcore q hp n hn hne true W hW]
    calc
      _ ≤ ∫⁻ X, ((n+1 : ℕ) : ℝ≥0∞) *
          projectedDiagonal (CFD.energy q) (containerFieldKernel q) n W true X
            ∂configLaw (CFD.energy q).geometry (n+1) :=
        lintegral_mono fun X => projectedDiagonal_le _ _ n W X
      _ = _ := lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)
  · rw [projectedPartition_zero_of_no_sector _ hp.1 n false W hne]
    exact zero_le

end SFLean.Full.W.CFD23
