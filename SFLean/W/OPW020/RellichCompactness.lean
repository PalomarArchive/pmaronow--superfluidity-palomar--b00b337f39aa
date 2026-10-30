module

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the dimension-generic cube Rellich donor of SlowEquilibration,
-- derived from openai/math fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb.
-- Changes: explicit named measures, local namespace, and specific imports.
public import SFLean.W.OPW020.RellichPoincare

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology
namespace SFLean.Full.W.OPW020

variable {d : ℕ} [NeZero d]

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/CorrugationCubePartition.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
def corrugationCubeCenter (o : (Fin d → ℝ)) (L : ℝ) (n : ℕ) (k : Fin d → Fin n) : (Fin d → ℝ) :=
  fun i ↦ o i + (L/(n:ℝ))*((k i:ℝ)+1/2)

omit [NeZero d] in
lemma corrugationCubeCenter_mem (o : (Fin d → ℝ)) {L : ℝ} (hL : 0 < L)
    {n : ℕ} (hn : 0 < n) (k : Fin d → Fin n) :
    corrugationCubeCenter o L n k ∈ Set.Icc o (fun i ↦ o i+L) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hR : 0 < L/(n:ℝ) := div_pos hL hnR
  have hRn : (L/(n:ℝ))*(n:ℝ) = L := div_mul_cancel₀ L hnR.ne'
  constructor <;> intro i
  · dsimp [corrugationCubeCenter]
    have hk : (0:ℝ) ≤ (k i:ℝ) := by positivity
    nlinarith
  · dsimp [corrugationCubeCenter]
    have hk : (k i:ℝ)+1 ≤ n := by exact_mod_cast (k i).isLt
    nlinarith

omit [NeZero d] in
lemma corrugationCube_ball_inside (o : (Fin d → ℝ)) {L : ℝ} (hL : 0 < L)
    {n : ℕ} (hn : 0 < n) (k : Fin d → Fin n) :
    ball (corrugationCubeCenter o L n k) ((L/(n:ℝ))/2) ⊆
      interior (Set.Icc o (fun i ↦ o i+L)) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hR : 0 < L/(n:ℝ) := div_pos hL hnR
  have hRn : (L/(n:ℝ))*(n:ℝ) = L := div_mul_cancel₀ L hnR.ne'
  intro x hx
  rw [← pi_univ_Icc,interior_pi_set Set.finite_univ]
  intro i _
  change x i ∈ interior (Icc (o i) (o i+L))
  rw [interior_Icc]
  constructor
  all_goals
    have hxi : |x i-corrugationCubeCenter o L n k i| < (L/(n:ℝ))/2 := by
      have hnorm := norm_le_pi_norm (x-corrugationCubeCenter o L n k) i
      exact lt_of_le_of_lt hnorm (by simpa [dist_eq_norm] using hx)
    have ha := abs_lt.mp hxi
    dsimp [corrugationCubeCenter] at ha
    have hk0 : (0:ℝ) ≤ (k i:ℝ) := by positivity
    have hk1 : (k i:ℝ)+1 ≤ n := by exact_mod_cast (k i).isLt
    nlinarith

omit [NeZero d] in
lemma corrugationCube_balls_disjoint (o : (Fin d → ℝ)) {L : ℝ} (hL : 0 < L)
    {n : ℕ} (hn : 0 < n) (k j : Fin d → Fin n) (hkj : k ≠ j) :
    Disjoint (ball (corrugationCubeCenter o L n k) ((L/(n:ℝ))/2))
      (ball (corrugationCubeCenter o L n j) ((L/(n:ℝ))/2)) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hR : 0 < L/(n:ℝ) := div_pos hL hnR
  obtain ⟨i,hi⟩ : ∃ i, k i ≠ j i := Function.ne_iff.mp hkj
  have hi' : (k i).val ≠ (j i).val := fun h ↦ hi (Fin.ext h)
  have hd : (1:ℝ) ≤ |(k i:ℝ)-(j i:ℝ)| := by
    rcases lt_or_gt_of_ne hi' with h | h
    · have hh : (k i:ℝ)+1 ≤ (j i:ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hh : (j i:ℝ)+1 ≤ (k i:ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  apply ball_disjoint_ball
  have hcoord := norm_le_pi_norm (corrugationCubeCenter o L n k-corrugationCubeCenter o L n j) i
  have he : ‖(corrugationCubeCenter o L n k-corrugationCubeCenter o L n j) i‖ =
      (L/(n:ℝ))*|(k i:ℝ)-(j i:ℝ)| := by
    change |(o i+_)-(o i+_)| = _
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hR]
    congr 2
    ring
  rw [he] at hcoord
  rw [dist_eq_norm]
  nlinarith

lemma unit_interval_subdivision {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht0 : 0 ≤ t) (htn : t ≤ n) :
    ∃ k : Fin n, (k:ℝ) ≤ t ∧ t ≤ (k:ℝ)+1 := by
  by_cases he : t = n
  · refine ⟨⟨n-1,by omega⟩,?_,?_⟩
    all_goals
      have hn1 : ((n-1:ℕ):ℝ)+1 = n := by exact_mod_cast (Nat.sub_add_cancel hn)
      change _ ≤ _
      rw [he]
      linarith
  · have ht : t < n := lt_of_le_of_ne htn he
    let k : ℕ := ⌊t⌋₊
    have hk0 : (k:ℝ) ≤ t := Nat.floor_le ht0
    have hk1 : t < (k:ℝ)+1 := Nat.lt_floor_add_one t
    have hkn : k < n := by exact_mod_cast (hk0.trans_lt ht)
    exact ⟨⟨k,hkn⟩,hk0,hk1.le⟩

omit [NeZero d] in
lemma corrugationCube_closed_cover (o : (Fin d → ℝ)) {L : ℝ} (hL : 0 < L)
    {n : ℕ} (hn : 0 < n) (x : (Fin d → ℝ)) (hx : x ∈ Set.Icc o (fun i ↦ o i+L)) :
    ∃ k : Fin d → Fin n,
      x ∈ closedBall (corrugationCubeCenter o L n k) ((L/(n:ℝ))/2) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hR : 0 < L/(n:ℝ) := div_pos hL hnR
  have hRn : (L/(n:ℝ))*(n:ℝ) = L := div_mul_cancel₀ L hnR.ne'
  have hk : ∀ i : Fin d, ∃ k : Fin n,
      (k:ℝ) ≤ (x i-o i)/(L/(n:ℝ)) ∧ (x i-o i)/(L/(n:ℝ)) ≤ (k:ℝ)+1 := by
    intro i
    apply unit_interval_subdivision hn
    · exact div_nonneg (sub_nonneg.mpr (hx.1 i)) hR.le
    · apply (div_le_iff₀ hR).mpr
      have hi := hx.2 i
      nlinarith
  choose k hk using hk
  refine ⟨k,?_⟩
  rw [mem_closedBall,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (L/(n:ℝ))/2)).mpr
  intro i
  have hlo := (le_div_iff₀ hR).mp (hk i).1
  have hhi := (div_le_iff₀ hR).mp (hk i).2
  change |x i-(o i+(L/(n:ℝ))*((k i:ℝ)+1/2))| ≤ _
  rw [abs_le]
  constructor <;> nlinarith

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealCubeCellPartition.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
def realCubeCell (n : ℕ) (k : Fin d → Fin n) : Set (Fin d → ℝ) :=
  realScaledCube d (corrugationCubeCenter (fun _ ↦ -1) 2 n k) (1/(n:ℝ))

omit [NeZero d] in
lemma realCubeCell_closedBall {n : ℕ} (hn : 0 < n) (k : Fin d → Fin n) :
    realCubeCell n k = closedBall (corrugationCubeCenter (fun _ ↦ -1) 2 n k) ((2/(n:ℝ))/2) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rw [realCubeCell,realScaledCube_eq_closedBall d _ (div_pos zero_lt_one hnR)]
  congr 1
  ring

omit [NeZero d] in
lemma realCubeCell_isCompact (n : ℕ) (k : Fin d → Fin n) : IsCompact (realCubeCell n k) :=
  realScaledCube_isCompact d _ _

omit [NeZero d] in
lemma realCubeCell_subset {n : ℕ} (hn : 0 < n) (k : Fin d → Fin n) :
    realCubeCell n k ⊆ realFinCube d := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rw [realCubeCell_closedBall hn k,← closure_ball _ (by positivity : (2/(n:ℝ))/2 ≠ 0)]
  have hb := (corrugationCube_ball_inside (fun _ ↦ -1) (by norm_num : (0:ℝ)<2) hn k).trans
    interior_subset
  have he : Icc (fun _ : Fin d ↦ (-1:ℝ)) (fun i ↦ (-1:ℝ)+2) = realFinCube d := by
    norm_num [realFinCube]
  rw [he] at hb
  exact closure_minimal hb (realFinCube_isCompact d).isClosed

omit [NeZero d] in
theorem realCubeCell_cover {n : ℕ} (hn : 0 < n) :
    (⋃ k : Fin d → Fin n, realCubeCell n k) = realFinCube d := by
  apply Subset.antisymm
  · exact iUnion_subset (realCubeCell_subset hn)
  · intro x hx
    have hx' : x ∈ Icc (fun _ : Fin d ↦ (-1:ℝ)) (fun i ↦ (-1:ℝ)+2) := by
      simpa [realFinCube,show (-1:ℝ)+2=1 by norm_num] using hx
    obtain ⟨k,hk⟩ := corrugationCube_closed_cover (fun _ ↦ -1) (by norm_num : (0:ℝ)<2) hn x hx'
    exact mem_iUnion.mpr ⟨k,by rwa [realCubeCell_closedBall hn k]⟩

lemma real_closedBall_ae_ball (c : (Fin d → ℝ)) (r : ℝ) :
    closedBall c r =ᵐ[(standardLaw _)] ball c r := by
  rw [ae_eq_set,closedBall_sdiff_ball,sdiff_eq_empty.mpr ball_subset_closedBall,measure_empty]
  exact ⟨Measure.addHaar_sphere (standardLaw _) c r,rfl⟩

lemma realCubeCell_pairwise_aedisjoint {n : ℕ} (hn : 0 < n) :
    Pairwise (AEDisjoint (standardLaw _) on (realCubeCell (d := d) n)) := by
  intro k j hkj
  change AEDisjoint (standardLaw _) (realCubeCell n k) (realCubeCell n j)
  rw [realCubeCell_closedBall hn k,realCubeCell_closedBall hn j]
  exact (corrugationCube_balls_disjoint (fun _ ↦ -1) (by norm_num : (0:ℝ)<2) hn k j hkj).aedisjoint.congr
    (real_closedBall_ae_ball _ _) (real_closedBall_ae_ball _ _)

theorem realCubeCell_integral_sum {n : ℕ} (hn : 0 < n)
    (F : (Fin d → ℝ) → ℝ) (hF : IntegrableOn F (realFinCube d) (standardLaw _)) :
    (∫ x in realFinCube d, F x ∂standardLaw _) = ∑ k : Fin d → Fin n, ∫ x in realCubeCell n k, F x ∂standardLaw _ := by
  have hi : IntegrableOn F (⋃ k : Fin d → Fin n, realCubeCell n k) (standardLaw _) := by
    rwa [realCubeCell_cover hn]
  have h := integral_iUnion_ae (fun k ↦ (realCubeCell_isCompact n k).measurableSet.nullMeasurableSet)
    (realCubeCell_pairwise_aedisjoint hn) hi
  simpa only [realCubeCell_cover hn,tsum_fintype] using h

omit [NeZero d] in
lemma realCubeCell_mass {n : ℕ} (hn : 0 < n) (k : Fin d → Fin n) :
    ((standardLaw _).restrict (realCubeCell n k)).real univ = (2/(n:ℝ))^d := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  simpa only [realCubeCell,mul_one_div] using
    realScaledCube_mass d (corrugationCubeCenter (fun _ ↦ -1) 2 n k) (div_pos zero_lt_one hnR)

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealCubeCellApproximation.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
def realCubeCellMean (W : (Fin d → ℝ) → ℝ) (n : ℕ) (k : Fin d → Fin n) : ℝ :=
  (∫ x in realCubeCell n k, W x ∂standardLaw _)/(2/(n:ℝ))^d

omit [NeZero d] in
lemma realCubeCell_poincare {n : ℕ} (hn : 0 < n) (k : Fin d → Fin n)
    (W : (Fin d → ℝ) → ℝ) (hW : ContDiff ℝ ∞ W) :
    (∫ x in realCubeCell n k, (W x-realCubeCellMean W n k)^2 ∂standardLaw _) ≤
      (4/(n:ℝ)^2)*(∫ x in realCubeCell n k, ∑ i, (coordPartial W x i)^2 ∂standardLaw _) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have h := real_scaledCube_poincare d (corrugationCubeCenter (fun _ ↦ -1) 2 n k)
    (div_pos zero_lt_one hnR) W hW
  simpa only [realCubeCell,realCubeCellMean,mul_one_div,div_pow,one_pow,mul_one_div] using h

theorem realCubeCell_total_error {n : ℕ} (hn : 0 < n)
    (W : (Fin d → ℝ) → ℝ) (hW : ContDiff ℝ ∞ W) :
    (∑ k : Fin d → Fin n, ∫ x in realCubeCell n k, (W x-realCubeCellMean W n k)^2 ∂standardLaw _) ≤
      (4/(n:ℝ)^2)*(∫ x in realFinCube d, ∑ i, (coordPartial W x i)^2 ∂standardLaw _) := by
  have h := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin d → Fin n))) ↦
    realCubeCell_poincare hn k W hW)
  rw [← Finset.mul_sum,← realCubeCell_integral_sum hn] at h
  · exact h
  · exact realFinCube_integrable d _
      (continuous_finsetSum _ (fun i _ ↦ (real_coordPartial_smooth W hW i).continuous.pow 2))

omit [NeZero d] in
lemma realCubeCell_mean_square_le {n : ℕ} (hn : 0 < n) (k : Fin d → Fin n)
    (W : (Fin d → ℝ) → ℝ) (hW : Continuous W) :
    (2/(n:ℝ))^d*(realCubeCellMean W n k)^2 ≤ ∫ x in realCubeCell n k, W x^2 ∂standardLaw _ := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  let : IsFiniteMeasure ((standardLaw _).restrict (realCubeCell n k)) :=
    isFiniteMeasure_restrict.mpr (realCubeCell_isCompact n k).measure_ne_top
  have h := real_mean_square_contraction ((standardLaw _).restrict (realCubeCell n k))
    (by rw [realCubeCell_mass hn]; positivity) W
    (hW.continuousOn.integrableOn_compact (realCubeCell_isCompact n k))
    ((hW.pow 2).continuousOn.integrableOn_compact (realCubeCell_isCompact n k))
  simpa only [realCubeCell_mass hn,realCubeCellMean] using h

omit [NeZero d] in
lemma realCubeCell_mean_bound {n : ℕ} (hn : 0 < n) (k : Fin d → Fin n)
    (W : (Fin d → ℝ) → ℝ) (hW : Continuous W) {C : ℝ} (hC : 0 ≤ C)
    (hbound : (∫ x in realFinCube d, W x^2 ∂standardLaw _) ≤ C) :
    |realCubeCellMean W n k| ≤ C/(2/(n:ℝ))^d+1 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hm : 0 < (2/(n:ℝ))^d := by positivity
  have hi := setIntegral_mono_set (realFinCube_integrable d _ (hW.pow 2))
    (Filter.Eventually.of_forall (fun x ↦ sq_nonneg (W x)))
    (realCubeCell_subset hn k).eventuallyLE
  have hs := (realCubeCell_mean_square_le hn k W hW).trans (hi.trans hbound)
  have hs' : (realCubeCellMean W n k)^2 ≤ C/(2/(n:ℝ))^d := by
    apply (le_div_iff₀ hm).mpr
    simpa only [mul_comm] using hs
  have hv : 0 ≤ C/(2/(n:ℝ))^d := div_nonneg hC hm.le
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (realCubeCellMean W n k-1),sq_nonneg (realCubeCellMean W n k+1)]

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealCubeCellDistance.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
omit [NeZero d] in
lemma realCubeCellMean_sub (n : ℕ) (k : Fin d → Fin n)
    (W V : (Fin d → ℝ) → ℝ) (hW : Continuous W) (hV : Continuous V) :
    realCubeCellMean (fun x ↦ W x-V x) n k = realCubeCellMean W n k-realCubeCellMean V n k := by
  unfold realCubeCellMean
  rw [integral_sub (hW.continuousOn.integrableOn_compact (realCubeCell_isCompact n k))
    (hV.continuousOn.integrableOn_compact (realCubeCell_isCompact n k)),sub_div]

theorem realCubeCell_square_decomposition {n : ℕ} (hn : 0 < n)
    (W : (Fin d → ℝ) → ℝ) (hW : Continuous W) :
    (∫ x in realFinCube d, W x^2 ∂standardLaw _) =
      (∑ k : Fin d → Fin n, ∫ x in realCubeCell n k, (W x-realCubeCellMean W n k)^2 ∂standardLaw _)+
      ∑ k : Fin d → Fin n, (2/(n:ℝ))^d*(realCubeCellMean W n k)^2 := by
  rw [realCubeCell_integral_sum hn (fun x ↦ W x^2) (realFinCube_integrable d _ (hW.pow 2)),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  let : IsFiniteMeasure ((standardLaw _).restrict (realCubeCell n k)) :=
    isFiniteMeasure_restrict.mpr (realCubeCell_isCompact n k).measure_ne_top
  have h := real_mean_square_decomposition ((standardLaw _).restrict (realCubeCell n k))
    (by rw [realCubeCell_mass hn]; positivity) W
    (hW.continuousOn.integrableOn_compact (realCubeCell_isCompact n k))
    ((hW.pow 2).continuousOn.integrableOn_compact (realCubeCell_isCompact n k)) 0
  simpa only [sub_zero,realCubeCell_mass hn,realCubeCellMean] using h

theorem realCubeCell_square_bound {n : ℕ} (hn : 0 < n)
    (W : (Fin d → ℝ) → ℝ) (hW : ContDiff ℝ ∞ W) :
    (∫ x in realFinCube d, W x^2 ∂standardLaw _) ≤
      (4/(n:ℝ)^2)*(∫ x in realFinCube d, ∑ i, (coordPartial W x i)^2 ∂standardLaw _)+
      ∑ k : Fin d → Fin n, (2/(n:ℝ))^d*(realCubeCellMean W n k)^2 := by
  rw [realCubeCell_square_decomposition hn W hW.continuous]
  exact add_le_add (realCubeCell_total_error hn W hW) le_rfl

omit [NeZero d] in
lemma real_cube_energy_sub (W V : (Fin d → ℝ) → ℝ)
    (hW : ContDiff ℝ ∞ W) (hV : ContDiff ℝ ∞ V) :
    (∫ x in realFinCube d, ∑ i, (coordPartial (fun y ↦ W y-V y) x i)^2 ∂standardLaw _) ≤
      2*((∫ x in realFinCube d, ∑ i, (coordPartial W x i)^2 ∂standardLaw _)+
        (∫ x in realFinCube d, ∑ i, (coordPartial V x i)^2 ∂standardLaw _)) := by
  have hp (x : (Fin d → ℝ)) (i : Fin d) :
      coordPartial (fun y ↦ W y-V y) x i = coordPartial W x i-coordPartial V x i := by
    simp only [coordPartial,fderiv_fun_sub (hW.differentiable (by simp) x)
      (hV.differentiable (by simp) x),_root_.sub_apply]
  have hc (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F) :
      Continuous (fun x ↦ ∑ i, (coordPartial F x i)^2) :=
    continuous_finsetSum _ (fun i _ ↦ (real_coordPartial_smooth F hF i).continuous.pow 2)
  have hpt (x : (Fin d → ℝ)) : (∑ i, (coordPartial (fun y ↦ W y-V y) x i)^2) ≤
      2*((∑ i, (coordPartial W x i)^2)+(∑ i, (coordPartial V x i)^2)) := by
    simp_rw [hp]
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (coordPartial W x i+coordPartial V x i)]
  have h := setIntegral_mono_on (μ := (standardLaw _))
    (realFinCube_integrable d _ (hc _ (hW.sub hV)))
    (realFinCube_integrable d _ (((hc W hW).add (hc V hV)).const_mul 2))
    (realFinCube_isCompact d).measurableSet (fun x _ ↦ hpt x)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (realFinCube_integrable d _ (hc W hW))
    (realFinCube_integrable d _ (hc V hV))] at h
  exact h

theorem realCubeCell_distance_bound {n : ℕ} (hn : 0 < n)
    (W V : (Fin d → ℝ) → ℝ) (hW : ContDiff ℝ ∞ W) (hV : ContDiff ℝ ∞ V) :
    (∫ x in realFinCube d, (W x-V x)^2 ∂standardLaw _) ≤
      (8/(n:ℝ)^2)*((∫ x in realFinCube d, ∑ i, (coordPartial W x i)^2 ∂standardLaw _)+
        (∫ x in realFinCube d, ∑ i, (coordPartial V x i)^2 ∂standardLaw _))+
      ∑ k : Fin d → Fin n, (2/(n:ℝ))^d*(realCubeCellMean W n k-realCubeCellMean V n k)^2 := by
  have h := realCubeCell_square_bound hn (fun x ↦ W x-V x) (hW.sub hV)
  simp_rw [realCubeCellMean_sub n _ W V hW.continuous hV.continuous] at h
  have he := mul_le_mul_of_nonneg_left (real_cube_energy_sub W V hW hV)
    (show 0 ≤ 4/(n:ℝ)^2 by positivity)
  have ht := h.trans (add_le_add he le_rfl)
  rw [← mul_assoc (4/(n:ℝ)^2) 2,show (4/(n:ℝ)^2)*2=8/(n:ℝ)^2 by ring] at ht
  exact ht

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealCubeEnergyCompactness.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
theorem real_countable_cube_energy_subsequence {P : Type*} [Countable P]
    (W : P → ℕ → (Fin d → ℝ) → ℝ)
    (hW : ∀ p j, ContDiff ℝ ∞ (W p j)) (C : P → ℝ) (hC : ∀ p, 0 < C p)
    (hbound : ∀ p j, (∫ x in realFinCube d, (W p j x)^2 ∂standardLaw _)+
      (∫ x in realFinCube d, ∑ i, (coordPartial (W p j) x i)^2 ∂standardLaw _) ≤ C p) :
    ∃ nu : ℕ → ℕ, StrictMono nu ∧ ∀ p, ∀ eps > 0, ∃ N : ℕ,
      ∀ i ≥ N, ∀ j ≥ N, (∫ x in realFinCube d, (W p (nu i) x-W p (nu j) x)^2 ∂standardLaw _) < eps := by
  have hs (p : P) (j : ℕ) : (∫ x in realFinCube d, (W p j x)^2 ∂standardLaw _) ≤ C p :=
    (le_add_of_nonneg_right (integral_nonneg (fun x ↦ Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)))).trans (hbound p j)
  have he (p : P) (j : ℕ) : (∫ x in realFinCube d, ∑ i, (coordPartial (W p j) x i)^2 ∂standardLaw _) ≤ C p :=
    (le_add_of_nonneg_left (integral_nonneg (fun x ↦ sq_nonneg (W p j x)))).trans (hbound p j)
  let localIndex := P × ((n : ℕ) × (Fin d → Fin (n+1)))
  let a : ℕ → localIndex → ℝ := fun j k ↦ realCubeCellMean (W k.1 j) (k.2.1+1) k.2.2
  let B : localIndex → ℝ := fun k ↦ C k.1/(2/((k.2.1+1:ℕ):ℝ))^d+1
  have hb (j : ℕ) (k : localIndex) : |a j k| ≤ B k :=
    realCubeCell_mean_bound (Nat.succ_pos k.2.1) k.2.2 (W k.1 j) (hW k.1 j).continuous (hC k.1).le (hs k.1 j)
  obtain ⟨f,nu,hnu,ht⟩ := real_countable_bounded_subsequence a B hb
  refine ⟨nu,hnu,?_⟩
  intro p eps heps
  obtain ⟨m,hm⟩ := exists_nat_gt (32*C p/eps)
  have hnR : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m))
  have hn0 : (0:ℝ) < ((m+1:ℕ):ℝ) := zero_lt_one.trans_le hnR
  have hsize : 16*C p/((m+1:ℕ):ℝ)^2 < eps/2 := by
    have hbig : 32*C p/eps < ((m+1:ℕ):ℝ) := hm.trans (by exact_mod_cast Nat.lt_succ_self m)
    have hh := (div_lt_iff₀ heps).mp hbig
    have hsquare : ((m+1:ℕ):ℝ) ≤ ((m+1:ℕ):ℝ)^2 := by nlinarith
    apply (div_lt_iff₀ (sq_pos_of_pos hn0)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsquare heps.le]
  obtain ⟨N,hN⟩ := real_finite_weighted_cauchy
    (fun (j : ℕ) (k : Fin d → Fin (m+1)) ↦ realCubeCellMean (W p (nu j)) (m+1) k)
    (fun k ↦ f ⟨p,m,k⟩) (fun _ ↦ (2/((m+1:ℕ):ℝ))^d)
    (fun _ ↦ by positivity) (fun k ↦ ht ⟨p,m,k⟩) (eps/2) (by linarith)
  refine ⟨N,fun i hi j hj ↦ ?_⟩
  have h := realCubeCell_distance_bound (Nat.succ_pos m) (W p (nu i)) (W p (nu j)) (hW p (nu i)) (hW p (nu j))
  have henergy := mul_le_mul_of_nonneg_left (add_le_add (he p (nu i)) (he p (nu j)))
    (show 0 ≤ 8/((m+1:ℕ):ℝ)^2 by positivity)
  have henergy' : (8/((m+1:ℕ):ℝ)^2)*
      ((∫ x in realFinCube d, ∑ k, (coordPartial (W p (nu i)) x k)^2 ∂standardLaw _)+
        (∫ x in realFinCube d, ∑ k, (coordPartial (W p (nu j)) x k)^2 ∂standardLaw _)) < eps/2 := by
    apply henergy.trans_lt
    calc
      _ = 16*C p/((m+1:ℕ):ℝ)^2 := by ring
      _ < _ := hsize
  exact h.trans_lt (by linarith [henergy',hN i hi j hj])

theorem real_cube_energy_subsequence (W : ℕ → (Fin d → ℝ) → ℝ)
    (hW : ∀ j, ContDiff ℝ ∞ (W j)) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ j, (∫ x in realFinCube d, (W j x)^2 ∂standardLaw _)+
      (∫ x in realFinCube d, ∑ i, (coordPartial (W j) x i)^2 ∂standardLaw _) ≤ C) :
    ∃ nu : ℕ → ℕ, StrictMono nu ∧ ∀ eps > 0, ∃ N : ℕ,
      ∀ i ≥ N, ∀ j ≥ N, (∫ x in realFinCube d, (W (nu i) x-W (nu j) x)^2 ∂standardLaw _) < eps := by
  obtain ⟨nu,hnu,h⟩ := real_countable_cube_energy_subsequence
    (fun _ : Unit ↦ W) (fun _ ↦ hW) (fun _ ↦ C) (fun _ ↦ hC) (fun _ ↦ hbound)
  exact ⟨nu,hnu,h ()⟩


end SFLean.Full.W.OPW020
