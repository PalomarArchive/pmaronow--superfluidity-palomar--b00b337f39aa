module

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from SlowEquilibration/GenericRellich.lean in the all-lean donor.
-- Its cube proof derives from openai/math at
-- fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb.
-- Changes: namespace relocation and explicit Lebesgue laws.
public import SFLean.W.THW002.Poincare

@[expose] public section

noncomputable section
open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology
namespace SFLean.Full.W.THW002
open SFLean.Full.Thermal.Energy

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
    closedBall c r =ᵐ[flatLaw d] ball c r := by
  rw [ae_eq_set,closedBall_sdiff_ball,sdiff_eq_empty.mpr ball_subset_closedBall,measure_empty]
  exact ⟨Measure.addHaar_sphere (flatLaw d) c r,rfl⟩

lemma realCubeCell_pairwise_aedisjoint {n : ℕ} (hn : 0 < n) :
    Pairwise (AEDisjoint (flatLaw d) on (realCubeCell (d := d) n)) := by
  intro k j hkj
  change AEDisjoint (flatLaw d) (realCubeCell n k) (realCubeCell n j)
  rw [realCubeCell_closedBall hn k,realCubeCell_closedBall hn j]
  exact (corrugationCube_balls_disjoint (fun _ ↦ -1) (by norm_num : (0:ℝ)<2) hn k j hkj).aedisjoint.congr
    (real_closedBall_ae_ball _ _) (real_closedBall_ae_ball _ _)

theorem realCubeCell_integral_sum {n : ℕ} (hn : 0 < n)
    (F : (Fin d → ℝ) → ℝ) (hF : IntegrableOn (μ := flatLaw d) F (realFinCube d)) :
    (∫ x in realFinCube d, F x ∂(flatLaw d)) = ∑ k : Fin d → Fin n, ∫ x in realCubeCell n k, F x ∂(flatLaw d) := by
  have hi : IntegrableOn (μ := flatLaw d) F (⋃ k : Fin d → Fin n, realCubeCell n k) := by
    rwa [realCubeCell_cover hn]
  have h := integral_iUnion_ae (fun k ↦ (realCubeCell_isCompact n k).measurableSet.nullMeasurableSet)
    (realCubeCell_pairwise_aedisjoint hn) hi
  simpa only [realCubeCell_cover hn,tsum_fintype] using h

omit [NeZero d] in
lemma realCubeCell_mass {n : ℕ} (hn : 0 < n) (k : Fin d → Fin n) :
    ((flatLaw d).restrict (realCubeCell n k)).real univ = (2/(n:ℝ))^d := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  simpa only [realCubeCell,mul_one_div] using
    realScaledCube_mass d (corrugationCubeCenter (fun _ ↦ -1) 2 n k) (div_pos zero_lt_one hnR)

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealCubeCellApproximation.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/

end SFLean.Full.W.THW002
