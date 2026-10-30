module

public import SFLean.W.ARM11.Minmax

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP12
open SFLean.Full.Thermal.Energy SFLean.Full.W.THW007

theorem fieldPairLaws {g : Geometry} {j : ℕ} (D : Submodule ℂ (Jet g j))
    {W : Point → ℝ} (hW : boundedField W) :
    SFLean.Full.Operators.FormPairLaws
      (D.comap (jetEquiv g j).toLinearMap : Set (HilbertJet g j))
      (fun u v => formPair W (jetEquiv g j u) (jetEquiv g j v))
      (fun u => fieldEnergy W (jetEquiv g j u)) := by
  refine ⟨fun u _ => SFLean.Full.W.THW005.formPair_self _ _,
    fun u _ v _ => SFLean.Full.W.THX001.formPair_star _ _ _, ?_, ?_⟩
  · intro u _ v _ w _
    dsimp only
    rw [map_add]
    exact SFLean.Full.W.THW005.formPair_add_right hW _ _ _
  · intro c u _ v _
    dsimp only
    rw [map_smul]
    exact SFLean.Full.W.THW005.formPair_smul_right _ c _ _

theorem fieldEnergy_lower_on_tail {g : Geometry} {j : ℕ}
    (D : Submodule ℂ (Jet g j)) {W : Point → ℝ} (hW : boundedField W)
    {a : ℕ → ℝ} {v : ℕ → Jet g j}
    (hon : Orthonormal ℂ (fun i => (v i).1))
    (hc : ∀ u ∈ D, u.1 ∈ closure
      (Submodule.span ℂ (range (fun i => (v i).1)) : Set (Scalar g j)))
    (ha : Monotone a)
    (he : ∀ i, v i ∈ D ∧ ∀ u ∈ D,
      formPair W u (v i) = (a i : ℂ) * inner ℂ u.1 (v i).1)
    (k : ℕ) (u : Jet g j) (hu : u ∈ D)
    (ht : ∀ i < k, inner ℂ (v i).1 u.1 = 0) :
    a k * ‖u.1‖ ^ 2 ≤ fieldEnergy W u := by
  let Q := D.comap (jetEquiv g j).toLinearMap
  let w : ℕ → Q := fun i => ARM11.liftTo D (v i) (he i).1
  have hs (i : ℕ) : SFLean.Full.Operators.scalar (w i : HilbertJet g j) = (v i).1 :=
    ARM11.scalar_liftTo D _ _
  have ho : Orthonormal ℂ (fun i => SFLean.Full.Operators.scalar (w i : HilbertJet g j)) := by
    simpa only [hs] using hon
  have hcomplete : ∀ z : Q, SFLean.Full.Operators.scalar (z : HilbertJet g j) ∈
      (Submodule.span ℂ (range (fun i =>
        SFLean.Full.Operators.scalar (w i : HilbertJet g j)))).topologicalClosure := by
    intro z
    simp only [hs]
    exact hc (jetEquiv g j z) z.property
  have heq : ∀ i (z : Q),
      formPair W (jetEquiv g j z) (jetEquiv g j (w i)) =
        (a i : ℂ) * inner ℂ (SFLean.Full.Operators.scalar (z : HilbertJet g j))
          (SFLean.Full.Operators.scalar (w i : HilbertJet g j)) := by
    intro i z
    rw [hs]
    change formPair W (jetEquiv g j z)
      (jetEquiv g j (ARM11.liftTo D (v i) (he i).1 : HilbertJet g j)) = _
    rw [ARM11.jetEquiv_liftTo]
    exact (he i).2 _ z.property
  obtain ⟨M, _, hM⟩ := hW.2
  have h := SFLean.Full.W.OPW064.eigenfamily_lower_on_tail Q (fieldPairLaws D hW)
    w a ho hcomplete ha heq ((j : ℝ) * M)
    (fun z => SFLean.Full.W.THX001.shifted_energy_nonneg hW
      (fun x => (hM x).2) (jetEquiv g j z))
    k (ARM11.liftTo D u hu) (by simpa only [hs, ARM11.scalar_liftTo] using ht)
  simpa only [ARM11.scalar_liftTo, ARM11.jetEquiv_liftTo] using h

theorem fieldEnergy_finite_eigen_sum {ι : Type*} [Fintype ι] {g : Geometry} {j : ℕ}
    (D : Submodule ℂ (Jet g j)) {W : Point → ℝ} (hW : boundedField W)
    {v : ι → Jet g j} {a : ι → ℝ}
    (hv : Orthonormal ℂ (fun i => (v i).1))
    (he : ∀ i, v i ∈ D ∧ ∀ u ∈ D,
      formPair W u (v i) = (a i : ℂ) * inner ℂ u.1 (v i).1)
    (c : ι → ℂ) :
    fieldEnergy W (∑ i, c i • v i) = ∑ i, a i * ‖c i‖ ^ 2 := by
  let u : Jet g j := ∑ i, c i • v i
  have hu : u ∈ D := D.sum_mem fun i _ => D.smul_mem (c i) (he i).1
  have hc : formPair W u u = ∑ i, (a i : ℂ) * (‖c i‖ ^ 2 : ℝ) := by
    dsimp only [u] at ⊢
    rw [SFLean.Full.W.THW005.formPair_sum_right hW]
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

/-- Ordered complete weak eigenvectors determine the minmax values on any
scalar-injective jet submodule, including the distinguished carrier. -/
theorem field_ordered_weak_minmax {g : Geometry} {j : ℕ}
    (D : Submodule ℂ (Jet g j))
    (hinj : Set.InjOn Prod.fst (D : Set (Jet g j)))
    {W : Point → ℝ} (hW : boundedField W) {a : ℕ → ℝ} {v : ℕ → Jet g j}
    (hon : Orthonormal ℂ (fun i => (v i).1))
    (hc : ∀ u ∈ D, u.1 ∈ closure
      (Submodule.span ℂ (range (fun i => (v i).1)) : Set (Scalar g j)))
    (ha : Monotone a)
    (he : ∀ i, v i ∈ D ∧ ∀ u ∈ D,
      formPair W u (v i) = (a i : ℂ) * inner ℂ u.1 (v i).1)
    (k : ℕ) : minmaxOn (D : Set (Jet g j)) (fieldEnergy W) k = (a k : EReal) := by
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
    have hmin : minmaxOn (D : Set (Jet g j)) (fieldEnergy W) k ≤
        levelSup (fieldEnergy W) E := by
      apply sInf_le
      exact ⟨E, inferInstance, hdim, hsub, rfl⟩
    apply hmin.trans
    apply sSup_le
    rintro z ⟨u, hu, hn, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    have hv : Orthonormal ℂ (fun i : Fin (k+1) => (v i).1) :=
      hon.comp _ Fin.val_injective
    have hbound : fieldEnergy W (∑ i : Fin (k+1), c i • v i) ≤
        a k * ‖(∑ i : Fin (k+1), c i • v i).1‖ ^ 2 := by
      rw [fieldEnergy_finite_eigen_sum D hW hv (fun i => he i) c,
        SFLean.Full.W.THW005.orthonormal_scalar_sum_norm_sq hv c, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (ha (by omega : i.val ≤ k)) (sq_nonneg _)
    rw [hn, one_pow, mul_one] at hbound
    exact_mod_cast hbound
  · unfold minmaxOn
    apply le_sInf
    rintro z ⟨E, hfd, hdim, hE, rfl⟩
    let _ := hfd
    obtain ⟨u, hu, hn, ht⟩ := ARM11.exists_unit_tail D hinj E hE k hdim v
    have h := fieldEnergy_lower_on_tail D hW hon hc ha he k u (hE hu) ht
    have hbound : a k ≤ fieldEnergy W u := by
      simpa only [hn, one_pow, mul_one] using h
    exact (EReal.coe_le_coe_iff.mpr hbound).trans (le_sSup ⟨u, hu, hn, rfl⟩)

theorem distinguished_minmax_of_eigenbasis {g : Geometry} {r : ℝ} {n : ℕ}
    {W : Point → ℝ} (hW : boundedField W) {a : ℕ → ℝ} {v : ℕ → Jet g (n+1)}
    (hon : Orthonormal ℂ (fun i => (v i).1))
    (hc : closure (Submodule.span ℂ (range (fun i => (v i).1)) : Set (Scalar g (n+1))) =
      closure (Prod.fst '' distinguishedDomain g r n))
    (ha : Monotone a)
    (he : ∀ i, v i ∈ distinguishedDomain g r n ∧ ∀ u ∈ distinguishedDomain g r n,
      formPair W u (v i) = (a i : ℂ) * inner ℂ u.1 (v i).1)
    (k : ℕ) : minmaxOn (distinguishedDomain g r n) (fieldEnergy W) k = (a k : EReal) := by
  apply field_ordered_weak_minmax (ARM11.distinguishedSubmodule g r n)
    (ARM11.distinguished_scalar_injective g r n) hW hon ?_ ha he k
  intro u hu
  rw [hc]
  exact subset_closure ⟨u, hu, rfl⟩

theorem distinguishedPartition_of_eigenbasis {p : Parameters} {n : ℕ}
    {W : Point → ℝ} (hW : boundedField W) {a : ℕ → ℝ}
    {v : ℕ → Jet p.geometry (n+1)}
    (hon : Orthonormal ℂ (fun i => (v i).1))
    (hc : closure (Submodule.span ℂ (range (fun i => (v i).1)) : Set (Scalar p.geometry (n+1))) =
      closure (Prod.fst '' distinguishedDomain p.geometry (radius p) n))
    (ha : Monotone a)
    (he : ∀ i, v i ∈ distinguishedDomain p.geometry (radius p) n ∧
      ∀ u ∈ distinguishedDomain p.geometry (radius p) n,
        formPair W u (v i) = (a i : ℂ) * inner ℂ u.1 (v i).1) :
    distinguishedPartition p (n+1) W = ∑' k, ENNReal.ofReal (Real.exp (-a k/p.T)) := by
  rw [distinguishedPartition, ite_eq_right (Nat.succ_ne_zero n)]
  change (∑' k, heatWeight p.T (minmaxOn
    (distinguishedDomain p.geometry (radius p) n) (fieldEnergy W) k)) = _
  apply tsum_congr
  intro k
  rw [distinguished_minmax_of_eigenbasis hW hon hc ha he k]
  simp only [heatWeight, EReal.coe_ne_top, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe]

end SFLean.Full.W.DEDUP12
