module

public import SFLean.Full.Routes.ProbabilityNodes
public import OAI.Analysis.HardSphere.Paths.NearPotential
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.Finset.Pi

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW066
open SFLean.Full.Routes

theorem floor_step_bound (x y : ℝ) (h : |x - y| ≤ 1 / 2) :
    (⌊x⌋ - ⌊y⌋).natAbs ≤ 1 := by
  have hx := Int.floor_le x
  have hy := Int.floor_le y
  have hx' := Int.lt_floor_add_one x
  have hy' := Int.lt_floor_add_one y
  have hh := abs_le.mp h
  have h1 : (⌊x⌋ : ℤ) - ⌊y⌋ < 2 := by exact_mod_cast (show (⌊x⌋ : ℝ) - ⌊y⌋ < 2 by linarith)
  have h2 : (-2 : ℤ) < ⌊x⌋ - ⌊y⌋ := by exact_mod_cast (show (-2 : ℝ) < ⌊x⌋ - ⌊y⌋ by linarith)
  omega

theorem winding_floor_step (K : ℕ) (ω : Noise) (j : Fin 2) (s : ℕ) (hs : s < K) :
    (⌊position ω j (min (s+1) (K-(s+1)))⌋ -
      ⌊position ω j (min s (K-s))⌋).natAbs ≤ 1 := by
  apply floor_step_bound
  have h := OAI.HardSphere.DyadicSkeleton.position_lipschitz ω j
    (min (s+1) (K-(s+1))) (min s (K-s))
  have hf := OAI.HardSphere.DyadicSkeleton.fold_time_lipschitz K (s+1) s
    (by omega) (by omega)
  have he : |((s+1:ℕ):ℝ) - s| = 1 := by push_cast; norm_num
  rw [he] at hf
  change |position ω j _ - position ω j _| ≤ _ at h
  linarith

theorem refine_length (x y : Vertex) :
    (refine x y).length = 1 + (intCoord y 0-intCoord x 0).natAbs +
      (intCoord y 1-intCoord x 1).natAbs + (intCoord y 2-intCoord x 2).natAbs := by
  simp [refine, axisTail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem winding_step_length (K : ℕ) (ω : WindingSeed K) (s : ℕ) (hs : s < K) :
    ((refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast).length ≤ 3 := by
  have h0 : (intCoord (windingBase K ω (s+1)) 0 -
      intCoord (windingBase K ω s) 0).natAbs = 1 := by
    simp [windingBase, intCoord, ofInt]
  have h1 := winding_floor_step K ω.2 0 s hs
  have h2 := winding_floor_step K ω.2 1 s hs
  simp only [List.length_dropLast, refine_length]
  simp [windingBase, intCoord, ofInt] at ⊢
  omega

theorem winding_length_le (K : ℕ) (ω : WindingSeed K) :
    (winding K ω).length ≤ 3*K := by
  have h : ((List.range K).flatMap fun s =>
      (refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast).length ≤ 3*K := by
    rw [List.length_flatMap]
    calc
      _ ≤ ((List.range K).map fun _ => 3).sum := by
        apply List.sum_le_sum
        intro s hs
        exact winding_step_length K ω s (List.mem_range.mp hs)
      _ = _ := by simp [Nat.mul_comm]
  simpa [winding, windingLift, SFLean.Full.Routes.segment] using h

theorem coordDist_eq_minAbs {K : ℕ} [NeZero K] (x y : Cell K) (i : Fin 3) :
    coordDist x y i = (x.coord i-y.coord i).valMinAbs.natAbs := by
  rcases K with _ | k
  · exact (NeZero.ne 0 rfl).elim
  · rcases le_total (y.coord i).val (x.coord i).val with h | h
    · rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h]
      simp [coordDist, Nat.dist_eq_sub_of_le_right h]
    · rw [← ZMod.natAbs_valMinAbs_neg, neg_sub,
        ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h]
      simp [coordDist, Nat.dist_eq_sub_of_le h]

theorem ball_card_le {K : ℕ} [NeZero K] (y : Cell K) (r : ℕ) (s : Finset (Cell K))
    (hs : ∀ x ∈ s, dist x y ≤ r) : s.card ≤ (2*r+1)^3 := by
  let f : Cell K → Fin 3 → ℤ := fun x i => (x.coord i-y.coord i).valMinAbs
  have hf : Function.Injective f := by
    intro x z hxz
    cases x with | mk x => cases z with | mk z =>
    apply congrArg Cell.mk
    funext i
    exact sub_left_injective (ZMod.injective_valMinAbs (congrFun hxz i))
  have hi : s.image f ⊆ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(r:ℤ)) r) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    apply Fintype.mem_piFinset.mpr
    intro i
    have h : (f x i).natAbs ≤ r := by
      rw [← coordDist_eq_minAbs]
      exact (Finset.le_sup (Finset.mem_univ i)).trans (hs x hx)
    simp only [Finset.mem_Icc]
    omega
  calc
    s.card = (s.image f).card := (Finset.card_image_of_injective s hf).symm
    _ ≤ _ := Finset.card_le_card hi
    _ = (2*r+1)^3 := by simp; omega

theorem soft_series_summable (Rc : ℕ) (hRc : 1 ≤ Rc) :
    Summable (fun r : ℕ => (2*(r:ℝ)+1)^3 * Real.exp (-(r:ℝ)/Rc)) := by
  have hp : 0 < (Rc : ℝ) := by exact_mod_cast hRc
  have hs (k : ℕ) := Real.summable_pow_mul_exp_neg_nat_mul k (inv_pos.mpr hp)
  convert ((hs 3).mul_left 8).add (((hs 2).mul_left 12).add
    (((hs 1).mul_left 6).add (hs 0))) using 1
  funext r
  have he : -(Rc:ℝ)⁻¹ * r = -(r:ℝ)/Rc := by ring
  rw [he]
  ring

def softSeries (Rc : ℕ) : ℝ :=
  ∑' r : ℕ, (2*(r:ℝ)+1)^3 * Real.exp (-(r:ℝ)/Rc)

theorem softSeries_nonneg (Rc : ℕ) : 0 ≤ softSeries Rc :=
  tsum_nonneg (fun _ => by positivity)

theorem soft_sum_le {K : ℕ} [NeZero K] (Rc : ℕ) (hRc : 1 ≤ Rc)
    (y : Cell K) (s : Finset (Cell K)) :
    (∑ x ∈ s, Real.exp (-(dist x y:ℝ)/Rc)) ≤ softSeries Rc := by
  let N := s.sup (fun x => dist x y)
  have hd : ∀ x ∈ s, dist x y ∈ Finset.range (N+1) := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun x => dist x y) hx))
  rw [← Finset.sum_fiberwise_of_maps_to hd]
  calc
    _ ≤ ∑ r ∈ Finset.range (N+1), (2*(r:ℝ)+1)^3 * Real.exp (-(r:ℝ)/Rc) := by
      apply Finset.sum_le_sum
      intro r hr
      have hc := ball_card_le y r (s.filter (fun x => dist x y = r))
        (by intro x hx; exact (Finset.mem_filter.mp hx).2.le)
      calc
        _ = ((s.filter (fun x => dist x y = r)).card : ℝ) * Real.exp (-(r:ℝ)/Rc) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_congr rfl
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.exp_nonneg _)
    _ ≤ _ := (soft_series_summable Rc hRc).sum_le_tsum _ (fun _ _ => by positivity)

abbrev TorusIndex (K : ℕ) := Fin K × (Fin K × Fin K)

def grid {K : ℕ} (v : TorusIndex K) : Cell K :=
  ⟨![(v.1.val : ZMod K),(v.2.1.val : ZMod K),(v.2.2.val : ZMod K)]⟩

theorem grid_injective (K : ℕ) [NeZero K] : Function.Injective (@grid K) := by
  intro x y h
  have h0 := congrArg (fun z : Cell K => (z.coord 0).val) h
  have h1 := congrArg (fun z : Cell K => (z.coord 1).val) h
  have h2 := congrArg (fun z : Cell K => (z.coord 2).val) h
  simp [grid, ZMod.val_natCast, Nat.mod_eq_of_lt] at h0 h1 h2
  exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2))

theorem grid_hard_sum_le {K : ℕ} [NeZero K] (r : ℕ) (y : Cell K) :
    (∑ v : TorusIndex K, if dist (grid v) y ≤ r then (1:ℝ) else 0) ≤ (2*(r:ℝ)+1)^3 := by
  let s := Finset.univ.filter (fun v : TorusIndex K => dist (grid v) y ≤ r)
  have hc := ball_card_le y r (s.image grid) (by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hv).2)
  rw [Finset.card_image_of_injective _ (grid_injective K)] at hc
  have he : (∑ v : TorusIndex K, if dist (grid v) y ≤ r then (1:ℝ) else 0) = s.card := by
    simp [s, Finset.sum_ite]
  rw [he]
  exact_mod_cast hc

theorem grid_soft_sum_le {K : ℕ} [NeZero K] (Rc : ℕ) (hRc : 1 ≤ Rc) (y : Cell K) :
    (∑ v : TorusIndex K, Real.exp (-(dist (grid v) y:ℝ)/Rc)) ≤ softSeries Rc := by
  convert soft_sum_le Rc hRc y (Finset.univ.image grid) using 1
  rw [Finset.sum_image (by intro x hx y hy h; exact grid_injective K h)]

theorem hardTest_grid_sum_le {K : ℕ} [NeZero K] (r : ℕ) (P : List (Cell K)) :
    (∑ v : TorusIndex K, hardTest r P (grid v)) ≤ P.length * (2*(r:ℝ)+1)^3 := by
  induction P with
  | nil => simp [hardTest]
  | cons y P ih =>
    have he (x : Cell K) : hardTest r (y::P) x =
        (if dist x y ≤ r then 1 else 0) + hardTest r P x := by
      by_cases h : dist x y ≤ r <;> simp [hardTest, h, add_comm]
    simp only [he, Finset.sum_add_distrib]
    have h := grid_hard_sum_le r y
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

theorem softTest_grid_sum_le {K : ℕ} [NeZero K] (Rc : ℕ) (hRc : 1 ≤ Rc)
    (P : List (Cell K)) :
    (∑ v : TorusIndex K, softTest Rc P (grid v)) ≤ P.length * softSeries Rc := by
  induction P with
  | nil => simp [softTest]
  | cons y P ih =>
    simp only [softTest, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ⊢
    have h := grid_soft_sum_le Rc hRc y
    change _ ≤ _ at ih
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    change _ + (∑ v : TorusIndex K, softTest Rc P (grid v)) ≤ _
    nlinarith

end SFLean.Full.W.RTW066
