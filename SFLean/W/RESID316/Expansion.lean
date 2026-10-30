module

public import SFLean.Full.Contrib.RESID316.LabelledModes
public import SFLean.W.RESID316.Blocks
public import SFLean.W.RESID316.Forms
public import SFLean.W.RESID316.Symmetry
public import SFLean.W.RESID01.Levels
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace SFLean.Full.W.RESID316
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID01 SFLean.Full.Contrib.RESID316

theorem productModeEnergy_eq_occupationEnergy {g : Geometry} {O : Set Point}
    {a : ℝ} {j : ℕ} (m : ProductMode g O a j) :
    productModeEnergy m = occupationEnergy (tupleOccupation m) :=
  (tupleOccupation_energy (fun k : Mode g O a =>
    (oneParticleLevel g O a k.val).toReal) m).symm

theorem BoseSpectralExpansionStatement_of_labelledTensorEigenmodes
    (h : LabelledTensorEigenmodesStatement) : BoseSpectralExpansionStatement := by
  classical
  intro a ha g hg O hO hfinite j hj
  obtain ⟨v, hv, hd, he, hsp, hc⟩ := h a ha g hg O hO hfinite j hj
  let f : ProductMode g O a j → Occupation g O a j := tupleOccupation
  have hf (n : Occupation g O a j) : (f ⁻¹' {n}).Finite :=
    tupleOccupation_finite_fiber n
  have hsurj : Function.Surjective f := tupleOccupation_surjective _ _
  let s : Occupation g O a j → Finset (ProductMode g O a j) := fun n => (hf n).toFinset
  have hne (n : Occupation g O a j) : (s n).Nonempty := by
    obtain ⟨m, hm⟩ := hsurj n
    exact ⟨m, (hf n).mem_toFinset.mpr hm⟩
  have hdis : Pairwise (fun n l => Disjoint (s n) (s l)) := by
    intro n l hnl
    apply Finset.disjoint_left.mpr
    intro m hm hl
    exact hnl (((hf n).mem_toFinset.mp hm).symm.trans ((hf l).mem_toFinset.mp hl))
  let b : Occupation g O a j → Scalar g j := fun n =>
    blockVector (fun m => (v m).1) (s n)
  refine ⟨b, blocks_orthonormal _ hv s hne hdis, ?_⟩
  intro u hu
  have hlu : u ∈ formDomain g (-1) j O false :=
    bosonicDomain_subset_labelled g (-1) j O hu
  have hspan : u.1 ∈ (Submodule.span ℂ (range (fun m => (v m).1))).topologicalClosure := by
    have hclosed : IsClosed {w : Jet g j | w.1 ∈
        (Submodule.span ℂ (range (fun m => (v m).1))).topologicalClosure} :=
      isClosed_closure.preimage continuous_fst
    exact closure_minimal hsp hclosed hlu
  have hconst (m l : ProductMode g O a j) (hml : f m = f l) :
      inner ℂ (v m).1 u.1 = inner ℂ (v l).1 u.1 :=
    symmetric_coefficients_on_fibres (fun m => (v m).1) hc u hu m l hml
  have hmass := parseval_on_span_closure (fun m => (v m).1) hv u.1 hspan
  have hbmass := fibre_block_hasSum f hf hsurj (fun m => (v m).1) u.1 hconst hmass
  have hnonneg (m : ProductMode g O a j) :
      0 ≤ productModeEnergy m * ‖inner ℂ (v m).1 u.1‖ ^ 2 := by
    apply mul_nonneg ?_ (sq_nonneg _)
    exact Finset.sum_nonneg (fun i _ => SFLean.Full.W.RESID01.modeEnergy_nonneg hg ha.le (m i))
  have hfinite := finite_weak_energy a ha.le v productModeEnergy hv hd he u hlu
  have hsum : Summable (fun m => productModeEnergy m * ‖inner ℂ (v m).1 u.1‖ ^ 2) :=
    summable_of_sum_le hnonneg hfinite
  have hbound := hsum.tsum_le_of_sum_le hfinite
  have hweight : HasSum
      (fun m => occupationEnergy (f m) * ‖inner ℂ (v m).1 u.1‖ ^ 2)
      (∑' m, productModeEnergy m * ‖inner ℂ (v m).1 u.1‖ ^ 2) := by
    simpa only [f, ← productModeEnergy_eq_occupationEnergy] using hsum.hasSum
  have hbenergy := fibre_block_weighted_hasSum f hf hsurj
    (fun m => (v m).1) u.1 occupationEnergy hconst hweight
  exact ⟨hbmass, hbenergy.summable, hbenergy.tsum_eq.trans_le hbound⟩

end SFLean.Full.W.RESID316
