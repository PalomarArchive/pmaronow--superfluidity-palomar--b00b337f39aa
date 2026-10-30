module

public import SFLean.Full.Normal.WeakFoundationNodes
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX032

open SFLean.Full.Normal SFLean.Full.Operators

theorem finite_minimum_attained {ι : Type*} [Finite ι] [Nonempty ι] (u : ι → ℝ) :
    ∃ i, u i = sInf (Set.range u) :=
  (Set.range_nonempty u).csInf_mem (Set.finite_range u)

theorem finite_minimum_le {ι : Type*} [Finite ι] (u : ι → ℝ) (i : ι) :
    sInf (Set.range u) ≤ u i :=
  csInf_le (Set.finite_range u).bddBelow (Set.mem_range_self i)

theorem finite_minimum_lipschitz {α ι : Type*} [PseudoMetricSpace α]
    [Fintype ι] [Nonempty ι] (f : ι → α → ℝ) (K : ι → ℝ≥0)
    (hf : ∀ i, LipschitzWith (K i) (f i)) :
    LipschitzWith (∑ i, K i) (fun x => sInf (Set.range (fun i => f i x))) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  obtain ⟨i, hi⟩ := finite_minimum_attained (fun i => f i y)
  have hK : K i ≤ ∑ j, K j :=
    Finset.single_le_sum (fun j _ => (zero_le : (0 : ℝ≥0) ≤ K j)) (Finset.mem_univ i)
  calc
    sInf (Set.range (fun j => f j x)) ≤ f i x := finite_minimum_le _ i
    _ ≤ f i y + (∑ j, K j) * dist x y := ((hf i).weaken hK).le_add_mul x y
    _ = sInf (Set.range (fun j => f j y)) + (∑ j, K j) * dist x y := by rw [hi]

theorem lipschitz_ofReal {α : Type*} [PseudoMetricSpace α] {f : α → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) : LipschitzWith K (fun x => (f x : ℂ)) := by
  simpa only [one_mul, Function.comp_def] using
    Complex.isometry_ofReal.lipschitzWith.comp hf

theorem derivatives_eq_at_contact {u v : ℝ → ℝ} {u' v' : ℂ} {t : ℝ}
    (hu : HasDerivAt (fun s => (u s : ℂ)) u' t)
    (hv : HasDerivAt (fun s => (v s : ℂ)) v' t)
    (hle : ∀ s, u s ≤ v s) (heq : u t = v t) : u' = v' := by
  have hur : HasDerivAt u u'.re t := by
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hvr : HasDerivAt v v'.re t := by
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hv
  have hmin : IsLocalMin (fun s => v s - u s) t := by
    apply Filter.Eventually.of_forall
    intro s
    change v t - u t ≤ v s - u s
    rw [heq, sub_self]
    exact sub_nonneg.mpr (hle s)
  have hre : u'.re = v'.re := (sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hvr.sub hur))).symm
  calc
    u' = (u'.re : ℂ) := hu.unique hur.ofReal_comp
    _ = (v'.re : ℂ) := congrArg Complex.ofReal hre
    _ = v' := (hv.unique hvr.ofReal_comp).symm

theorem coordinateShift_zero (n : ℕ) (L : Length) (Z : Configuration n L)
    (p : Direction n) : coordinateShift n L Z p 0 = Z := by
  simp [coordinateShift]

theorem slice_weak_gradient (hmem : CoordinateMemLpStatement)
    (hibp : CoordinateIntegrationByPartsStatement) (n : ℕ) (L : Length)
    (f : Configuration n L → ℂ) (K : ℝ≥0) (hf : LipschitzWith K f) :
    ∃ h, HasWeakGradient n L f h ∧
      ∀ᵐ Z ∂torusLaw n L, ∀ p, h p Z = sliceDerivative n L f p Z := by
  obtain ⟨hm, hs⟩ := hmem n L f K hf
  let h : Direction n → TorusL2 n L := fun p => (hs p).toLp (sliceDerivative n L f p)
  have hae : ∀ᵐ Z ∂torusLaw n L, ∀ p, h p Z = sliceDerivative n L f p Z :=
    ae_all_iff.mpr (fun p => MemLp.coeFn_toLp (hs p))
  refine ⟨h, ⟨hm, ?_⟩, hae⟩
  intro τ hτ p
  obtain ⟨hi, hj, he⟩ := hibp n L f K hf τ hτ p
  have hp : (fun Z => h p Z * τ Z) =ᵐ[torusLaw n L]
      (fun Z => sliceDerivative n L f p Z * τ Z) := by
    filter_upwards [hae] with Z hZ
    rw [hZ p]
  exact ⟨hi, hj.congr hp.symm, he.trans (congrArg Neg.neg (integral_congr_ae hp).symm)⟩

theorem weak_gradient_eq_slices (hmem : CoordinateMemLpStatement)
    (hibp : CoordinateIntegrationByPartsStatement) (hunique : WeakGradientUniqueStatement)
    (n : ℕ) (L : Length) (f : Configuration n L → ℂ) (K : ℝ≥0)
    (hf : LipschitzWith K f) (g : Direction n → TorusL2 n L)
    (hg : HasWeakGradient n L f g) :
    ∀ᵐ Z ∂torusLaw n L, ∀ p, g p Z = sliceDerivative n L f p Z := by
  obtain ⟨h, hh, he⟩ := slice_weak_gradient hmem hibp n L f K hf
  have hgh : g = h := hunique n L f g h hg hh
  rw [hgh]
  exact he

theorem FiniteMinimumAssemblyStatement_holds :
    SFLean.Full.Normal.FiniteMinimumAssemblyStatement := by
  intro hslice hmem hibp _hscalar _hlocal hunique n m L f K hf g hg
  let u : Configuration n L → ℝ := fun Z => sInf (Set.range (fun i => f i Z))
  have hu : LipschitzWith (∑ i, K i) u := finite_minimum_lipschitz f K hf
  have huc : LipschitzWith (∑ i, K i) (fun Z => (u Z : ℂ)) := lipschitz_ofReal hu
  obtain ⟨h, hh, hhe⟩ := slice_weak_gradient hmem hibp n L _ _ huc
  refine ⟨h, hh, ?_⟩
  have hgs : ∀ᵐ Z ∂torusLaw n L, ∀ i p,
      g i p Z = sliceDerivative n L (fun Y => (f i Y : ℂ)) p Z :=
    ae_all_iff.mpr (fun i => weak_gradient_eq_slices hmem hibp hunique n L _ _
      (lipschitz_ofReal (hf i)) (g i) (hg i))
  have hds : ∀ᵐ Z ∂torusLaw n L, ∀ p,
      HasDerivAt (fun t => (u (coordinateShift n L Z p t) : ℂ))
        (sliceDerivative n L (fun Y => (u Y : ℂ)) p Z) 0 :=
    ae_all_iff.mpr (fun p => ((hslice n L _ _ huc p).2).mono (fun _ hZ => hZ.1))
  have hfs : ∀ᵐ Z ∂torusLaw n L, ∀ i p,
      HasDerivAt (fun t => (f i (coordinateShift n L Z p t) : ℂ))
        (sliceDerivative n L (fun Y => (f i Y : ℂ)) p Z) 0 :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun p =>
      ((hslice n L _ _ (lipschitz_ofReal (hf i)) p).2).mono (fun _ hZ => hZ.1)))
  filter_upwards [hhe, hgs, hds, hfs] with Z hheZ hgsZ hdsZ hfsZ
  obtain ⟨i, hi⟩ := finite_minimum_attained (fun i => f i Z)
  refine ⟨i, hi, ?_⟩
  intro p
  rw [hheZ p, hgsZ i p]
  apply derivatives_eq_at_contact (hdsZ p) (hfsZ i p)
  · intro t
    exact finite_minimum_le (fun j => f j (coordinateShift n L Z p t)) i
  · simpa only [coordinateShift_zero] using hi.symm

end SFLean.Full.W.NIX032
