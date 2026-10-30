module

public import SFLean.W.THX005.FormEnergy
public import SFLean.W.THW062.EntropyBasics

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THX005

open SFLean.Full.Thermal.Energy

theorem orthonormal_parseval_on_closure {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {v : ι → E} (hv : Orthonormal ℂ v) {x : E}
    (hx : x ∈ (Submodule.span ℂ (range v)).topologicalClosure) :
    HasSum (fun i => ‖inner ℂ (v i) x‖ ^ 2) (‖x‖ ^ 2) := by
  let H := (Submodule.span ℂ (range v)).topologicalClosure
  let : IsClosed (H : Set E) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace H := inferInstance
  have hm (i : ι) : v i ∈ H :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  let w : ι → H := fun i => ⟨v i, hm i⟩
  have hw : Orthonormal ℂ w := hv.codRestrict H hm
  have hbot : (Submodule.span ℂ (range w))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    let K := (innerSL ℂ y.val).ker
    have hK : H ≤ K := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact (Submodule.mem_orthogonal' _ _).mp hy (w i)
          (Submodule.subset_span ⟨i, rfl⟩)
      · exact (innerSL ℂ y.val).isClosed_ker
    apply Subtype.ext
    exact inner_self_eq_zero.mp (hK y.property)
  let b : HilbertBasis ι ℂ H := HilbertBasis.mkOfOrthogonalEqBot hw hbot
  have hb (i : ι) : (b i).val = v i := by
    change (HilbertBasis.mkOfOrthogonalEqBot hw hbot i).val = v i
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have h := OAI.HardSphere.Density.parseval b (⟨x, hx⟩ : H)
  change HasSum (fun i => ‖inner ℂ (b i).val x‖ ^ 2) (‖x‖ ^ 2) at h
  simpa only [hb] using h

theorem mixed_shifted_energy_bound {I K : Type*}
    {a : I → K → ℝ} (ha : ∀ i k, 0 ≤ a i k)
    (hrow : ∀ i, HasSum (a i) 1) {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1)
    {e : K → ℝ} {C : ℝ} (he : ∀ k, 0 ≤ e k + C)
    {U : I → ℝ} (hU : Summable (fun i => p i * U i))
    (hrowE : ∀ i, Summable (fun k => (e k + C) * a i k) ∧
      (∑' k, (e k + C) * a i k) ≤ U i) :
    HasSum (fun k => ∑' i, a i k * p i) 1 ∧
    Summable (fun k => (e k + C) * (∑' i, a i k * p i)) ∧
    (∑' k, (e k + C) * (∑' i, a i k * p i)) ≤ ∑' i, p i * U i := by
  have hmass := THW062.overlap_row_product_hasSum ha hrow hp hp1
  have hdiag : HasSum (fun k => ∑' i, a i k * p i) 1 := by
    have hs : Summable (fun k => ∑' i, a i k * p i) := hmass.summable.prod_symm.prod
    have ht : (∑' k, ∑' i, a i k * p i) = 1 :=
      hmass.summable.tsum_comm.trans
        (hmass.summable.tsum_prod.symm.trans hmass.tsum_eq)
    exact ht ▸ hs.hasSum
  let f : I × K → ℝ := fun z => p z.1 * ((e z.2 + C) * a z.1 z.2)
  have hf (z : I × K) : 0 ≤ f z := mul_nonneg (hp _) (mul_nonneg (he _) (ha _ _))
  have hfs (i : I) : Summable (fun k => f (i,k)) := (hrowE i).1.mul_left (p i)
  have hfle (i : I) : (∑' k, f (i,k)) ≤ p i * U i := by
    simpa only [f, tsum_mul_left] using mul_le_mul_of_nonneg_left (hrowE i).2 (hp i)
  have hfo : Summable (fun i => ∑' k, f (i,k)) :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun k => hf _) hfle hU
  have hsum : Summable f := (summable_prod_of_nonneg hf).mpr
    ⟨hfs, hfo⟩
  have heq (k : K) : (e k + C) * (∑' i, a i k * p i) = ∑' i, f (i,k) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    dsimp only [f]
    ring
  refine ⟨hdiag, ?_, ?_⟩
  · simp_rw [heq]
    exact hsum.prod_symm.prod
  · calc
      _ = ∑' k, ∑' i, f (i,k) := tsum_congr heq
      _ = ∑' i, ∑' k, f (i,k) := hsum.tsum_comm
      _ ≤ ∑' i, p i * U i := hfo.tsum_le_tsum hfle hU

def spectralDiagonal {g : Geometry} {j : ℕ} (σ : State g j)
    (v : ℕ → Jet g j) (k : ℕ) : ℝ :=
  ∑' i : {i : ℕ // 0 < σ.weight i},
    ‖inner ℂ (v k).1 (σ.vector i.val).1‖ ^ 2 * σ.weight i.val

theorem state_spectral_overlap_rows {g : Geometry} {r : ℝ} {j : ℕ}
    {σ : State g j} (hσ : stateValid r univ σ)
    {v : ℕ → Jet g j} (hv : Orthonormal ℂ (fun k => (v k).1))
    (hc : closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j)) =
      scalarCarrier g r j true) (i : {i : ℕ // 0 < σ.weight i}) :
    HasSum (fun k => ‖inner ℂ (v k).1 (σ.vector i.val).1‖ ^ 2) 1 := by
  have hi : (σ.vector i.val).1 ∈
      (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure := by
    change (σ.vector i.val).1 ∈
      closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j))
    rw [hc]
    exact subset_closure ⟨σ.vector i.val, (hσ.2.2.1 i.val i.property).1, rfl⟩
  simpa only [(hσ.2.2.1 i.val i.property).2, one_pow] using
    orthonormal_parseval_on_closure hv hi

theorem state_spectral_energy_bound {g : Geometry} {r : ℝ} {j : ℕ}
    {σ : State g j} (hσ : stateValid r univ σ) (hK : finiteKinetic σ)
    {W : Point → ℝ} {M : ℝ} (hW : boundedField W)
    (hM : ∀ x, 0 ≤ W x ∧ W x ≤ M)
    {v : ℕ → Jet g j} {e : ℕ → ℝ}
    (hv : Orthonormal ℂ (fun k => (v k).1))
    (he : ∀ k, weakEigenvector g r j W (e k) (v k))
    (hc : closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j)) =
      scalarCarrier g r j true) :
    HasSum (spectralDiagonal σ v) 1 ∧
    Summable (fun k => (e k + (j : ℝ) * M) * spectralDiagonal σ v k) ∧
    (∑' k, (e k + (j : ℝ) * M) * spectralDiagonal σ v k) ≤
      stateKinetic σ - expect σ (particleSum W) + (j : ℝ) * M := by
  let C : ℝ := (j : ℝ) * M
  have hsource : HasSum (fun i => σ.weight i * (fieldEnergy W (σ.vector i) + C))
      (stateKinetic σ - expect σ (particleSum W) + C) := by
    convert (state_fieldEnergy_hasSum hσ hK hW).add (hσ.2.1.mul_right C) using 1
    · funext i; ring
    · ring
  have hsourceI : HasSum
      (fun i : {i : ℕ // 0 < σ.weight i} => σ.weight i.val *
        (fieldEnergy W (σ.vector i.val) + C))
      (stateKinetic σ - expect σ (particleSum W) + C) := by
    apply (hasSum_subtype_iff_of_support_subset (s := {i | 0 < σ.weight i}) ?_).mpr hsource
    intro i hi
    have hwi : σ.weight i ≠ 0 := by
      intro hzero
      exact hi (by simp [hzero])
    exact lt_of_le_of_ne (hσ.1 i) (Ne.symm hwi)
  have hrowE (i : {i : ℕ // 0 < σ.weight i}) :
      Summable (fun k => (e k + C) * ‖inner ℂ (v k).1 (σ.vector i.val).1‖ ^ 2) ∧
      (∑' k, (e k + C) * ‖inner ℂ (v k).1 (σ.vector i.val).1‖ ^ 2) ≤
        fieldEnergy W (σ.vector i.val) + C := by
    simpa only [(hσ.2.2.1 i.val i.property).2, one_pow, mul_one, C] using
      spectral_form_bound hW hM hv he (σ.vector i.val) (hσ.2.2.1 i.val i.property).1
  have h := mixed_shifted_energy_bound (fun _ _ => sq_nonneg _)
    (state_spectral_overlap_rows hσ hv hc) (fun i => hσ.1 i.val)
    (THW062.positive_weights_hasSum (THW062.spectralStateValid_of_stateValid hσ))
    (fun k => by dsimp only [C]; linarith [weakEigenvalue_lower hW hM hv he k])
    hsourceI.summable hrowE
  refine ⟨h.1, h.2.1, ?_⟩
  simpa only [spectralDiagonal, hsourceI.tsum_eq, C] using h.2.2

theorem state_entropy_le_spectral_crossEntropy {g : Geometry} {r : ℝ} {j : ℕ}
    {σ : State g j} (hσ : stateValid r univ σ) (hS : finiteEntropy σ)
    {v : ℕ → Jet g j} (hv : Orthonormal ℂ (fun k => (v k).1))
    (hc : closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j)) =
      scalarCarrier g r j true)
    {q : ℕ → ℝ} (hq : ∀ k, 0 < q k) (hq1 : HasSum q 1) {B : ℝ}
    (hB : HasSum (fun k => spectralDiagonal σ v k * (-Real.log (q k))) B) :
    entropy σ ≤ B := by
  have hspec := THW062.spectralStateValid_of_stateValid hσ
  have hw := THW062.positive_spectral_vectors_orthonormal hspec
  apply THW062.entropy_le_crossEntropy_of_overlap (fun _ _ => sq_nonneg _)
    (state_spectral_overlap_rows hσ hv hc)
    (fun k => by simpa only [norm_inner_symm] using hw.inner_products_summable (v k).1)
    (fun k => by simpa only [norm_inner_symm, hv.norm_eq_one, one_pow] using
      hw.tsum_inner_products_le (v k).1)
    (fun i => hσ.1 i.val) (THW062.positive_weights_hasSum hspec)
    (fun k => (hq k).le) hq1
    (fun _ k hz => False.elim ((hq k).ne' hz))
    (THW062.positive_entropy_hasSum hspec hS) hB

end SFLean.Full.W.THX005
