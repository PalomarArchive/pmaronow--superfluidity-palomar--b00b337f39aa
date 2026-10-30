module

public import SFLean.W.ARM11.Domain
public import SFLean.W.THW007.Core
public import SFLean.W.OPW064.SpectralBounds

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.ARM11

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

lemma zero_boundedField : boundedField (fun _ : Point => 0) :=
  ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩

lemma zero_fieldEnergy_nonneg {g : Geometry} {j : ℕ} (u : Jet g j) :
    0 ≤ fieldEnergy (fun _ => 0) u := by
  simpa [fieldEnergy, potential, particleSum] using kinetic_nonneg u

def liftTo {g : Geometry} {j : ℕ} (D : Submodule ℂ (Jet g j))
    (u : Jet g j) (hu : u ∈ D) : D.comap (jetEquiv g j).toLinearMap :=
  ⟨(jetEquiv g j).symm u, by
    change jetEquiv g j ((jetEquiv g j).symm u) ∈ D
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hu⟩

lemma jetEquiv_liftTo {g : Geometry} {j : ℕ} (D : Submodule ℂ (Jet g j))
    (u : Jet g j) (hu : u ∈ D) :
    jetEquiv g j (liftTo D u hu : HilbertJet g j) = u :=
  (jetEquiv g j).apply_symm_apply u

lemma scalar_liftTo {g : Geometry} {j : ℕ} (D : Submodule ℂ (Jet g j))
    (u : Jet g j) (hu : u ∈ D) :
    SFLean.Full.Operators.scalar (liftTo D u hu : HilbertJet g j) = u.1 :=
  congrArg Prod.fst (jetEquiv_liftTo D u hu)

lemma pairLaws {g : Geometry} {j : ℕ} (D : Submodule ℂ (Jet g j)) :
    SFLean.Full.Operators.FormPairLaws
      (D.comap (jetEquiv g j).toLinearMap : Set (HilbertJet g j))
      (fun u v => formPair (fun _ => 0) (jetEquiv g j u) (jetEquiv g j v))
      (fun u => fieldEnergy (fun _ => 0) (jetEquiv g j u)) := by
  refine ⟨fun u _ => SFLean.Full.W.THW005.formPair_self _ _,
    fun u _ v _ => SFLean.Full.W.THX001.formPair_star _ _ _, ?_, ?_⟩
  · intro u _ v _ w _
    dsimp only
    rw [map_add]
    exact SFLean.Full.W.THW005.formPair_add_right zero_boundedField _ _ _
  · intro c u _ v _
    dsimp only
    rw [map_smul]
    exact SFLean.Full.W.THW005.formPair_smul_right _ c _ _

lemma energy_lower_on_tail {g : Geometry} {j : ℕ} (D : Submodule ℂ (Jet g j))
    {a : ℕ → ℝ} {v : ℕ → Jet g j}
    (hon : Orthonormal ℂ (fun i => (v i).1))
    (hc : ∀ u ∈ D, u.1 ∈ closure
      (Submodule.span ℂ (range (fun i => (v i).1)) : Set (Scalar g j)))
    (ha : Monotone a)
    (he : ∀ i, v i ∈ D ∧ ∀ u ∈ D,
      formPair (fun _ => 0) u (v i) = (a i : ℂ) * inner ℂ u.1 (v i).1)
    (k : ℕ) (u : Jet g j) (hu : u ∈ D)
    (ht : ∀ i < k, inner ℂ (v i).1 u.1 = 0) :
    a k * ‖u.1‖ ^ 2 ≤ fieldEnergy (fun _ => 0) u := by
  let Q := D.comap (jetEquiv g j).toLinearMap
  let w : ℕ → Q := fun i => liftTo D (v i) (he i).1
  have hs (i : ℕ) : SFLean.Full.Operators.scalar (w i : HilbertJet g j) = (v i).1 :=
    scalar_liftTo D _ _
  have ho : Orthonormal ℂ (fun i => SFLean.Full.Operators.scalar (w i : HilbertJet g j)) := by
    simpa only [hs] using hon
  have hcomplete : ∀ z : Q, SFLean.Full.Operators.scalar (z : HilbertJet g j) ∈
      (Submodule.span ℂ (range (fun i =>
        SFLean.Full.Operators.scalar (w i : HilbertJet g j)))).topologicalClosure := by
    intro z
    simp only [hs]
    exact hc (jetEquiv g j z) z.property
  have heq : ∀ i (z : Q),
      formPair (fun _ => 0) (jetEquiv g j z) (jetEquiv g j (w i)) =
        (a i : ℂ) * inner ℂ (SFLean.Full.Operators.scalar (z : HilbertJet g j))
          (SFLean.Full.Operators.scalar (w i : HilbertJet g j)) := by
    intro i z
    rw [hs]
    change formPair (fun _ => 0) (jetEquiv g j z)
      (jetEquiv g j (liftTo D (v i) (he i).1 : HilbertJet g j)) = _
    rw [jetEquiv_liftTo]
    exact (he i).2 _ z.property
  have h := SFLean.Full.W.OPW064.eigenfamily_lower_on_tail Q (pairLaws D)
    w a ho hcomplete ha heq 0
    (fun z => by simpa using zero_fieldEnergy_nonneg (jetEquiv g j z))
    k (liftTo D u hu) (by simpa only [hs, scalar_liftTo] using ht)
  simpa only [scalar_liftTo, jetEquiv_liftTo] using h

lemma exists_unit_tail {g : Geometry} {j : ℕ} (D : Submodule ℂ (Jet g j))
    (hinj : Set.InjOn Prod.fst (D : Set (Jet g j)))
    (E : Submodule ℂ (Jet g j)) [FiniteDimensional ℂ E]
    (hE : E ≤ D) (k : ℕ) (hdim : Module.finrank ℂ E = k+1) (v : ℕ → Jet g j) :
    ∃ u ∈ E, ‖u.1‖ = 1 ∧ ∀ i < k, inner ℂ (v i).1 u.1 = 0 := by
  let f : E →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi fun i =>
    (innerSL ℂ (v i).1).toLinearMap.comp
      ((LinearMap.fst ℂ (Scalar g j) (Direction j → Scalar g j)).comp E.subtype)
  have hker : f.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [hdim])
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hscalar : (u : Jet g j).1 ≠ 0 := by
    intro hz
    have heq := hinj (hE u.property) D.zero_mem hz
    exact hu0 (Subtype.ext heq)
  let t : ℂ := (‖(u : Jet g j).1‖⁻¹ : ℝ)
  refine ⟨t • (u : Jet g j), E.smul_mem t u.property, ?_, ?_⟩
  · change ‖t • (u : Jet g j).1‖ = 1
    rw [norm_smul]
    simp [t, hscalar]
  · intro i hi
    have hfi := congrFun (show f u = 0 from hu) (⟨i, hi⟩ : Fin k)
    change inner ℂ (v i).1 (u : Jet g j).1 = 0 at hfi
    change inner ℂ (v i).1 (t • (u : Jet g j).1) = 0
    rw [inner_smul_right, hfi, mul_zero]

lemma finite_eigen_sum_energy {ι : Type*} [Fintype ι] {g : Geometry} {j : ℕ}
    (D : Submodule ℂ (Jet g j)) {v : ι → Jet g j} {a : ι → ℝ}
    (hv : Orthonormal ℂ (fun i => (v i).1))
    (he : ∀ i, v i ∈ D ∧ ∀ u ∈ D,
      formPair (fun _ => 0) u (v i) = (a i : ℂ) * inner ℂ u.1 (v i).1)
    (c : ι → ℂ) :
    fieldEnergy (fun _ => 0) (∑ i, c i • v i) = ∑ i, a i * ‖c i‖ ^ 2 := by
  let u : Jet g j := ∑ i, c i • v i
  have hu : u ∈ D := D.sum_mem fun i _ => D.smul_mem (c i) (he i).1
  have hc : formPair (fun _ => 0) u u = ∑ i, (a i : ℂ) * (‖c i‖ ^ 2 : ℝ) := by
    dsimp only [u] at ⊢
    rw [SFLean.Full.W.THW005.formPair_sum_right zero_boundedField]
    apply Finset.sum_congr rfl
    intro i _
    rw [SFLean.Full.W.THW005.formPair_smul_right, (he i).2 _ hu,
      SFLean.Full.W.THW005.scalar_sum, hv.inner_left_fintype c i]
    rw [mul_left_comm, RCLike.mul_conj]
    push_cast
    rfl
  rw [SFLean.Full.W.THW005.formPair_self] at hc
  have hr := congrArg Complex.re hc
  simpa only [u, Complex.ofReal_re, map_sum, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero] using hr

theorem ordered_weak_minmax {g : Geometry} {j : ℕ} (D : Submodule ℂ (Jet g j))
    (hinj : Set.InjOn Prod.fst (D : Set (Jet g j)))
    {a : ℕ → ℝ} {v : ℕ → Jet g j}
    (hon : Orthonormal ℂ (fun i => (v i).1))
    (hc : ∀ u ∈ D, u.1 ∈ closure
      (Submodule.span ℂ (range (fun i => (v i).1)) : Set (Scalar g j)))
    (ha : Monotone a)
    (he : ∀ i, v i ∈ D ∧ ∀ u ∈ D,
      formPair (fun _ => 0) u (v i) = (a i : ℂ) * inner ℂ u.1 (v i).1)
    (k : ℕ) : minmaxOn (D : Set (Jet g j)) (fieldEnergy (fun _ => 0)) k = (a k : EReal) := by
  apply le_antisymm
  · let E := Submodule.span ℂ (range (fun i : Fin (k+1) => v i))
    have : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ
      (finite_range (fun i : Fin (k+1) => v i))
    have hli : LinearIndependent ℂ (fun i : Fin (k+1) => v i) :=
      LinearIndependent.of_comp (LinearMap.fst ℂ (Scalar g j) (Direction j → Scalar g j))
        (hon.comp _ Fin.val_injective).linearIndependent
    have hdim : Module.finrank ℂ E = k+1 := by
      simpa [E] using finrank_span_eq_card hli
    have hsub : E ≤ D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (he i).1
    have hmin : minmaxOn (D : Set (Jet g j)) (fieldEnergy (fun _ => 0)) k ≤
        levelSup (fieldEnergy (fun _ => 0)) E := by
      apply sInf_le
      exact ⟨E, inferInstance, hdim, hsub, rfl⟩
    apply hmin.trans
    apply sSup_le
    rintro z ⟨u, hu, hn, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    have hv : Orthonormal ℂ (fun i : Fin (k+1) => (v i).1) :=
      hon.comp _ Fin.val_injective
    have hbound : fieldEnergy (fun _ => 0) (∑ i : Fin (k+1), c i • v i) ≤
        a k * ‖(∑ i : Fin (k+1), c i • v i).1‖ ^ 2 := by
      rw [finite_eigen_sum_energy D hv (fun i => he i) c,
        SFLean.Full.W.THW005.orthonormal_scalar_sum_norm_sq hv c, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (ha (by omega : i.val ≤ k)) (sq_nonneg _)
    rw [hn, one_pow, mul_one] at hbound
    exact_mod_cast hbound
  · unfold minmaxOn
    apply le_sInf
    rintro z ⟨E, hfd, hdim, hE, rfl⟩
    let _ := hfd
    obtain ⟨u, hu, hn, ht⟩ := exists_unit_tail D hinj E hE k hdim v
    have h := energy_lower_on_tail D hon hc ha he k u (hE hu) ht
    have hbound : a k ≤ fieldEnergy (fun _ => 0) u := by
      simpa only [hn, one_pow, mul_one] using h
    exact (EReal.coe_le_coe_iff.mpr hbound).trans (le_sSup ⟨u, hu, hn, rfl⟩)

end SFLean.Full.W.ARM11
