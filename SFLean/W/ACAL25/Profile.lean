module

public import SFLean.W.ACAL25.Cutoffs
public import SFLean.W.ACAL25.Smooth

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace SFLean.Full.W.ACAL25
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Fix2.THM1

theorem centralRoot_periodic (L : OAI.HardSphere.Length) (A : Finset Site)
    (chi : ℝ → ℝ) (x : Point) (z : Fin 3 → ℤ) :
    centralRootV2 (.torus L) A chi (fun c => x c+L.val*(z c : ℝ)) =
      centralRootV2 (.torus L) A chi x := by
  simp only [centralRootV2, coordinateDistance_periodic]

theorem centralProfile_periodic (L : OAI.HardSphere.Length) (A : Finset Site)
    (chi : ℝ → ℝ) (x : Point) (z : Fin 3 → ℤ) :
    centralProfileV2 (.torus L) A chi (fun c => x c+L.val*(z c : ℝ)) =
      centralProfileV2 (.torus L) A chi x := by
  simp only [centralProfileV2, centralRoot_periodic]

theorem particleSum_central_periodic (g : Geometry) (A : Finset Site)
    (chi : ℝ → ℝ) (j : ℕ) :
    periodicReal g j (particleSum (centralProfileV2 g A chi)) := by
  cases g with
  | container _ => trivial
  | torus L =>
    intro z X
    change (particleSum (centralProfileV2 (.torus L) A chi)
      (fun i c => X i c+L.val*(z i c : ℝ)) : ℂ) =
      (particleSum (centralProfileV2 (.torus L) A chi) X : ℂ)
    exact congrArg (fun t : ℝ => (t : ℂ))
      (Finset.sum_congr rfl fun i _ => centralProfile_periodic L A chi (X i) (z i))

theorem centralProfile_lipschitz (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : sitesValid g A) (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi)
    (D : ℝ≥0) (hd : ∀ t, |deriv chi t| ≤ D) :
    LipschitzWith (6*D) (centralProfileV2 g A chi) := by
  have hr := centralRoot_lipschitz g hg A hA chi hc D hd
  have hb : ∀ x, |centralRootV2 g A chi x| ≤ 1 := by
    intro x
    rw [abs_of_nonneg (centralRoot_mem g hg A hA chi hc x).1]
    exact (centralRoot_mem g hg A hA chi hc x).2
  have he : (3*D+3*D : ℝ≥0) = 6*D := by ring
  change LipschitzWith (6*D) (fun x => centralRootV2 g A chi x ^ 2)
  simpa only [he, pow_two] using lipschitz_mul_unit hr hr hb hb

theorem particleSum_central_multiplier (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : sitesValid g A) (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi)
    (D : ℝ≥0) (hd : ∀ t, |deriv chi t| ≤ D) (j : ℕ) :
    multiplierValid g j (particleSum (centralProfileV2 g A chi)) := by
  refine ⟨particleSum_central_periodic g A chi j, ?_, ?_, ?_⟩
  · intro pi X
    exact Equiv.sum_comp pi (fun i => centralProfileV2 g A chi (X i))
  · have hp : ∀ i : Fin j, LipschitzWith (6*D)
        (fun X : Config j => centralProfileV2 g A chi (X i)) := by
      intro i
      have he : LipschitzWith 1 (fun X : Config j => X i) := by
        apply LipschitzWith.of_dist_le_mul
        intro X Y
        simpa only [NNReal.coe_one, one_mul] using dist_le_pi_dist X Y i
      simpa only [mul_one, Function.comp_def] using
        (centralProfile_lipschitz g hg A hA chi hc D hd).comp he
    exact ⟨∑ _ : Fin j, (6*D), lipschitz_finset_sum Finset.univ
      (fun i (X : Config j) => centralProfileV2 g A chi (X i)) (fun _ => 6*D) (fun i _ => hp i)⟩
  · refine ⟨(j : ℝ), fun X => ?_⟩
    have hn : 0 ≤ particleSum (centralProfileV2 g A chi) X :=
      Finset.sum_nonneg fun i _ => (centralProfile_mem g hg A hA chi hc (X i)).1
    rw [abs_of_nonneg hn]
    calc
      _ ≤ ∑ _ : Fin j, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        (centralProfile_mem g hg A hA chi hc (X i)).2
      _ = _ := by simp

theorem cellTotal_eq_sum (g : Geometry) (A : Finset Site) {j : ℕ} (X : Config j) :
    cellTotal g A X = ∑ i, ∑ v ∈ A, if cellIndex g (X i) = v then (1 : ℝ) else 0 := by
  simp only [cellTotal, cellCount, ← Finset.sum_boole]
  exact Finset.sum_comm

theorem centralProfile_le_cell (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : sitesValid g A) (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi) (x : Point) :
    centralProfileV2 g A chi x ≤ ∑ v ∈ A, if cellIndex g x = v then (1 : ℝ) else 0 := by
  by_cases hz : centralRootV2 g A chi x = 0
  · simp only [centralProfileV2, hz, zero_pow (by norm_num : 2 ≠ 0)]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  · have hn : ∃ v ∈ A, cellRoot g chi v x ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (Finset.sum_eq_zero h)
    obtain ⟨v, hv, hh⟩ := hn
    have he := cellIndex_of_central g hg v (hA v hv) x fun c =>
      (cellRoot_nonzero g chi hc v x hh c).trans (by norm_num)
    have hs : (1 : ℝ) ≤ ∑ w ∈ A, if cellIndex g x = w then (1 : ℝ) else 0 := by
      have ht := Finset.single_le_sum (s := A) (f := fun w =>
        if cellIndex g x = w then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hv
      simpa [he] using ht
    exact (centralProfile_mem g hg A hA chi hc x).2.trans hs

theorem particleSum_central_le_cells (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : sitesValid g A) (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi)
    {j : ℕ} (X : Config j) : particleSum (centralProfileV2 g A chi) X ≤ cellTotal g A X := by
  rw [cellTotal_eq_sum]
  exact Finset.sum_le_sum fun i _ => centralProfile_le_cell g hg A hA chi hc (X i)

theorem particleSum_fderiv {j : ℕ} (f : Point → ℝ) (hf : Differentiable ℝ f)
    (X : Config j) (i : Fin j) (c : Fin 3) :
    fderiv ℝ (particleSum f) X (Pi.single i (Pi.single c 1)) =
      fderiv ℝ f (X i) (Pi.single c 1) := by
  have hh : HasFDerivAt (particleSum f)
      (∑ k : Fin j, (fderiv ℝ f (X k)).comp (ContinuousLinearMap.proj k)) X := by
    apply HasFDerivAt.fun_sum
    intro k _
    exact (hf (X k)).hasFDerivAt.comp X (hasFDerivAt_apply k X)
  rw [hh.fderiv]
  simp [ContinuousLinearMap.comp_apply, Pi.single_apply, apply_ite]

theorem centralProfile_fderiv_bound (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : sitesValid g A) (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi)
    (D : ℝ≥0) (hd : ∀ t, |deriv chi t| ≤ D) (x : Point) (c : Fin 3) :
    ‖fderiv ℝ (centralProfileV2 g A chi) x (Pi.single c 1)‖^2 ≤
      36*(D : ℝ)^2*centralProfileV2 g A chi x := by
  have hs := centralRoot_smooth g hg A chi hc
  have hl := centralRoot_lipschitz g hg A hA chi hc D hd
  have hb := coordinate_fderiv_bound _ (3*D) hl x c
  have he : fderiv ℝ (centralProfileV2 g A chi) x =
      (2*centralRootV2 g A chi x) • fderiv ℝ (centralRootV2 g A chi) x := by
    change fderiv ℝ (fun y => centralRootV2 g A chi y ^ 2) x = _
    simpa [nsmul_eq_mul] using
      ((hs.differentiable (by simp) x).hasFDerivAt.pow 2).fderiv
  rw [he, smul_apply, norm_smul, mul_pow]
  have hb' : ‖fderiv ℝ (centralRootV2 g A chi) x (Pi.single c 1)‖^2 ≤ 9*(D : ℝ)^2 := by
    change ‖fderiv ℝ (centralRootV2 g A chi) x (Pi.single c 1)‖ ≤ 3*(D : ℝ) at hb
    nlinarith [norm_nonneg (fderiv ℝ (centralRootV2 g A chi) x (Pi.single c 1)), D.coe_nonneg]
  have ht := mul_le_mul_of_nonneg_left hb' (sq_nonneg (2*centralRootV2 g A chi x))
  simp only [Real.norm_eq_abs, sq_abs] at ht ⊢
  convert ht using 1
  dsimp [centralProfileV2]
  ring

theorem particleSum_central_gradient (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (hA : sitesValid g A) (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi)
    (D : ℝ≥0) (hd : ∀ t, |deriv chi t| ≤ D) {j : ℕ} (X : Config j) :
    gradientSq (particleSum (centralProfileV2 g A chi)) X ≤
      (108*(D : ℝ)^2)*particleSum (centralProfileV2 g A chi) X := by
  have hf : Differentiable ℝ (centralProfileV2 g A chi) :=
    ((centralRoot_smooth g hg A chi hc).pow 2).differentiable (by simp)
  simp only [gradientSq, Direction, Fintype.sum_prod_type,
    particleSum_fderiv _ hf]
  calc
    _ ≤ ∑ i : Fin j, ∑ _ : Fin 3, 36*(D : ℝ)^2*centralProfileV2 g A chi (X i) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum fun c _ => centralProfile_fderiv_bound g hg A hA chi hc D hd (X i) c
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [particleSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

end SFLean.Full.W.ACAL25
