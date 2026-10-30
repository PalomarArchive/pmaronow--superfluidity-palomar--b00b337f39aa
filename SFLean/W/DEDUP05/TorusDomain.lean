module

public import SFLean.W.NIX023.SmoothClearance
public import SFLean.W.NIX024.SmoothMultiplier
public import SFLean.W.THW003.Identification

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.DEDUP05

open OAI OAI.HardSphere

theorem bounded_domain_scalar_limit {n : ℕ} {L : Length} {a : ℝ}
    (v : ℕ → HilbertJet n L)
    (hv : ∀ i, hilbertJetEquiv n L (v i) ∈ dirichletDomain n L a)
    (target : ScalarL2 n L) (M : ℝ) (hnorm : ∀ i, ‖v i‖ ≤ M)
    (hl : Tendsto (fun i => (hilbertJetEquiv n L (v i)).1) atTop (𝓝 target)) :
    ∃ w ∈ dirichletDomain n L a, w.1 = target := by
  let H := hilbertDomain n L a
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let U : ℕ → H := fun i => ⟨v i, hv i⟩
  obtain ⟨w, hw⟩ := NIX023.bounded_preimage_limit
    ((scalarEmbedding n L a).restrictScalars ℝ) U target M hnorm hl
  exact ⟨hilbertJetEquiv n L (w : HilbertJet n L), w.property, hw⟩

set_option maxHeartbeats 1200000 in
theorem insertion_of_smooth_sequence {n : ℕ} {L : Length} {a : ℝ}
    (f : ℕ → SmoothMultiplier (n+1) L)
    (hclear : ∀ i, InsertionClearance a (f i))
    (B C : ℝ≥0) (hb : ∀ i Z, ‖(f i).toFun Z‖ ≤ B)
    (hd : ∀ i p Z, ‖coordDerivative (n+1) L (f i).toFun p Z‖ ≤ C)
    (Φ : Configuration (n+1) L → ℂ) (hΦ : Continuous Φ)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (happ : ∀ i Z, dist ((f i).toFun Z) (Φ Z) ≤ ε i)
    {u : Jet n L} (hu : u ∈ dirichletDomain n L a) :
    ∃ v ∈ dirichletDomain (n+1) L a,
      ∀ᵐ Z ∂THW003.quotientLaw (n+1) L,
        v.1 Z = u.1 (Fin.tail Z) * Φ Z := by
  let v (i) : Jet (n+1) L := (f i).insertionJet u
  have hv (i) : v i ∈ dirichletDomain (n+1) L a :=
    (f i).insertionJet_mem_domain (hclear i) hu
  let t := configurationTailCLM n L
  let D : ℝ := ‖t u.1‖ + ∑ p : Direction n, ‖t (u.2 p)‖
  have hD : 0 ≤ D := add_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hD0 : ‖t u.1‖ ≤ D := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hDp (p : Direction (n+1)) : ‖t (insertionParentDerivative n L p u)‖ ≤ D := by
    rcases p with ⟨i,c⟩
    cases i using Fin.cases with
    | zero => simpa [insertionParentDerivative, t] using hD
    | succ i =>
      exact (Finset.single_le_sum (fun p (_ : p ∈ Finset.univ) => norm_nonneg (t (u.2 p)))
        (Finset.mem_univ (i,c))).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hm (i) (z : ScalarL2 n L) : ‖(f i).insertionScalar z‖ ≤ (B : ℝ) * ‖t z‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [L2Multiplier.coe_clm (f i).toFun (f i).memLp_top (t z)] with Z hZ
    change ‖(L2Multiplier.clm (f i).toFun (f i).memLp_top (t z)) Z‖ ≤ _
    rw [hZ, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb i Z) (norm_nonneg _)
  have hg (i) (p : Direction (n+1)) :
      ‖L2Multiplier.clm _ ((f i).partial_memLp_top p) (t u.1)‖ ≤ (C : ℝ) * ‖t u.1‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [L2Multiplier.coe_clm _ ((f i).partial_memLp_top p) (t u.1)] with Z hZ
    rw [hZ, norm_mul]
    exact mul_le_mul_of_nonneg_right (hd i p Z) (norm_nonneg _)
  let R : ℝ := ((B : ℝ) + C) * D
  have hscalar (i) : ‖(v i).1‖ ≤ R :=
    (hm i u.1).trans ((mul_le_mul_of_nonneg_left hD0 B.coe_nonneg).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right C.coe_nonneg) hD))
  have hgrad (i) (p : Direction (n+1)) : ‖(v i).2 p‖ ≤ R := by
    change ‖(f i).insertionScalar (insertionParentDerivative n L p u) +
      L2Multiplier.clm _ ((f i).partial_memLp_top p) (t u.1)‖ ≤ R
    calc
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ (B : ℝ) * ‖t (insertionParentDerivative n L p u)‖ + (C : ℝ) * ‖t u.1‖ :=
        add_le_add (hm i _) (hg i p)
      _ ≤ (B : ℝ) * D + (C : ℝ) * D := add_le_add
        (mul_le_mul_of_nonneg_left (hDp p) B.coe_nonneg)
        (mul_le_mul_of_nonneg_left hD0 C.coe_nonneg)
      _ = R := (add_mul _ _ _).symm
  let V (i) : HilbertJet (n+1) L := (hilbertJetEquiv (n+1) L).symm (v i)
  have hnorm (i) : ‖V i‖ ≤ Real.sqrt (∑ _ : Option (Direction (n+1)), R^2) := by
    rw [PiLp.norm_eq_of_L2]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro p _
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    cases p with
    | none => exact hscalar i
    | some p => exact hgrad i p
  have htop : MemLp Φ ∞ (THW003.quotientLaw (n+1) L) := by
    unfold THW003.quotientLaw
    exact hΦ.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htarget : MemLp (fun Z : Configuration (n+1) L => u.1 (Fin.tail Z) * Φ Z)
      2 (THW003.quotientLaw (n+1) L) := (memLp_configurationTail (Lp.memLp u.1)).mul htop
  let target : ScalarL2 (n+1) L := htarget.toLp _
  have hdiff (i) : ‖(v i).1 - target‖ ≤
      (ε i) * ‖t u.1‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (v i).1 target, coe_insertionScalar (f i) u.1,
      htarget.coeFn_toLp, coe_configurationTailCLM u.1] with Z hsub h1 h2 ht
    rw [hsub, Pi.sub_apply]
    change ‖((f i).insertionScalar u.1) Z - (htarget.toLp _) Z‖ ≤
      ε i * ‖(configurationTailCLM n L u.1) Z‖
    rw [h1, h2, ht]
    rw [mul_comm ((f i).toFun Z), ← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using happ i Z)
      (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hl : Tendsto (fun i => (v i).1) atTop (𝓝 target) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun i => norm_nonneg _) hdiff
    simpa only [zero_mul] using hε.mul_const ‖t u.1‖
  obtain ⟨w, hwDomain, hw⟩ := bounded_domain_scalar_limit V
    (fun i => by simpa only [V, ContinuousLinearEquiv.apply_symm_apply] using hv i)
    target _ hnorm (by simpa only [V, ContinuousLinearEquiv.apply_symm_apply] using hl)
  refine ⟨w, hwDomain, ?_⟩
  rw [hw]
  exact htarget.coeFn_toLp

set_option maxHeartbeats 1200000 in
theorem insertion_of_lipschitz_lift {n : ℕ} {L : Length} {a : ℝ}
    {Φ : Configuration (n+1) L → ℂ} {K : ℝ≥0} (hΦ : Continuous Φ)
    (hK : LipschitzWith K (fun x : NIX023.Flat (n+1) => Φ (euclideanProject L x)))
    (hc : ∃ δ : ℝ, 0 < δ ∧ ∀ Z, (∃ i : Fin n,
      torusDistance L (Z 0) (Z i.succ) < a + δ) → Φ Z = 0)
    {u : Jet n L} (hu : u ∈ dirichletDomain n L a) :
    ∃ v ∈ dirichletDomain (n+1) L a,
      ∀ᵐ Z ∂THW003.quotientLaw (n+1) L,
        v.1 Z = u.1 (Fin.tail Z) * Φ Z := by
  obtain ⟨δ, hδ, hc⟩ := hc
  let Ψ : ℕ → Configuration (n+1) L → ℂ := fun i =>
    NIX023.mollify L (NIX023.smoothingBump (n+1) hδ i) Φ
  have hΨ (i) : ContDiff ℝ ∞ (fun Y : LiftedConfiguration (n+1) =>
      Ψ i (project (n+1) L Y)) := NIX023.mollify_smooth L _ Φ hΦ
  let f (i) := SmoothMultiplier.ofSmooth (Ψ i) (hΨ i)
  have happ (i) (Z) : dist (Ψ i Z) (Φ Z) ≤ (K : ℝ) * NIX023.smoothingRadius δ i :=
    NIX023.mollify_approximation L _ hΦ hK Z
  let B : ℝ := (K : ℝ) + ‖(⟨Φ, hΦ⟩ : C(Configuration (n+1) L, ℂ))‖
  have hB : 0 ≤ B := add_nonneg K.coe_nonneg (norm_nonneg _)
  have hb (i) (Z) : ‖Ψ i Z‖ ≤ B := by
    calc
      ‖Ψ i Z‖ ≤ ‖Ψ i Z - Φ Z‖ + ‖Φ Z‖ := norm_le_norm_sub_add _ _
      _ ≤ (K : ℝ) * NIX023.smoothingRadius δ i +
          ‖(⟨Φ, hΦ⟩ : C(Configuration (n+1) L, ℂ))‖ :=
        add_le_add (by simpa only [dist_eq_norm] using happ i Z)
          ((⟨Φ, hΦ⟩ : C(Configuration (n+1) L, ℂ)).norm_coe_le_norm Z)
      _ ≤ B := add_le_add
        (mul_le_of_le_one_right K.coe_nonneg (NIX023.smoothingRadius_le hδ i).2) le_rfl
  let C : ℝ≥0 := K * ‖euclideanFlatten (n+1)‖₊
  have hLip (i) : LipschitzWith C
      (fun Y : LiftedConfiguration (n+1) => Ψ i (project (n+1) L Y)) := by
    have hm : LipschitzWith K (fun x : NIX023.Flat (n+1) =>
        Ψ i (euclideanProject L x)) := NIX023.mollify_lipschitz L _ hΦ hK
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    let T := euclideanFlatten (n+1)
    have ht : dist (T X) (T Y) ≤ ‖T‖ * dist X Y := by
      rw [dist_eq_norm, ← map_sub, dist_eq_norm]
      exact T.le_opNorm (X-Y)
    have hh := hm.dist_le_mul (T X) (T Y)
    change dist (Ψ i (project (n+1) L X)) (Ψ i (project (n+1) L Y)) ≤
      (K : ℝ) * dist (T X) (T Y) at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left ht K.coe_nonneg).trans_eq
      (by simp only [C, T, NNReal.coe_mul, coe_nnnorm, mul_assoc]))
  have hd (i) (p : Direction (n+1)) (Z) : ‖coordDerivative (n+1) L (Ψ i) p Z‖ ≤ C :=
    NIX023.derivative_le_lipschitz (hLip i) p Z
  have hclear (i) : InsertionClearance a (f i) := by
    have hz := NIX023.mollify_clearance (NIX023.smoothingBump (n+1) hδ i)
      (NIX023.smoothingRadius_le hδ i).1 hc
    have hclosed : IsClosed {Z : Configuration (n+1) L |
        ∀ k : Fin n, a + δ/2 ≤ torusDistance L (Z 0) (Z k.succ)} := by
      have hdist (k : Fin n) : Continuous (fun Z : Configuration (n+1) L =>
          torusDistance L (Z 0) (Z k.succ)) := by
        unfold torusDistance
        fun_prop
      simp only [ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le continuous_const (hdist k)
    have hs : tsupport (Ψ i) ⊆ {Z | ∀ k : Fin n,
        a + δ/2 ≤ torusDistance L (Z 0) (Z k.succ)} := by
      apply closure_minimal ?_ hclosed
      intro Z hZ k
      by_contra hk
      exact hZ (hz Z ⟨k, lt_of_not_ge hk⟩)
    intro Z hZ k
    change Z ∈ tsupport (Ψ i) at hZ
    exact lt_of_lt_of_le (by linarith : a < a + δ/2) (hs hZ k)
  exact insertion_of_smooth_sequence f hclear ⟨B,hB⟩ C hb hd Φ hΦ
    (fun i => (K : ℝ) * NIX023.smoothingRadius δ i)
    (by simpa only [mul_zero] using (NIX023.smoothingRadius_tendsto δ).const_mul (K : ℝ))
    happ hu

end SFLean.Full.W.DEDUP05
