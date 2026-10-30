module

public import SFLean.W.RTW066.Probability

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW066
open SFLean.Full.Routes

def windingSum {K : ℕ} (F : List (Cell K) → Cell K → ℝ)
    (z : WindingSeed K × WindingSeed K) : ℝ :=
  ∑ u ∈ Finset.range (K/2+1), ∑ s ∈ ({u,K-u} : Finset ℕ),
    F (winding K z.2) (project K (windingBase K z.1 s))

theorem windingSum_measurable {K : ℕ} (F : List (Cell K) → Cell K → ℝ) :
    Measurable (windingSum F) := by
  letI : MeasurableSpace (List (Cell K)) := ⊤
  have hs (s : ℕ) : Measurable (fun z : WindingSeed K × WindingSeed K =>
      F (winding K z.2) (project K (windingBase K z.1 s))) :=
    (measurable_of_countable (fun p : List (Cell K) × Cell K => F p.1 p.2)).comp
      (((measurable_winding K).comp measurable_snd).prodMk
        ((measurable_of_countable (project K)).comp
          ((measurable_windingBase K s).comp measurable_fst)))
  unfold windingSum
  exact Finset.measurable_sum _ (fun u hu => Finset.measurable_sum _ (fun s hs' => hs s))

theorem windingSum_nonneg {K : ℕ} (F : List (Cell K) → Cell K → ℝ)
    (hF : ∀ P x, 0 ≤ F P x) (z : WindingSeed K × WindingSeed K) :
    0 ≤ windingSum F z := by
  unfold windingSum
  exact Finset.sum_nonneg (fun u hu => Finset.sum_nonneg (fun s hs => hF _ _))

theorem windingSum_le {K : ℕ} (F : List (Cell K) → Cell K → ℝ)
    (hF : ∀ P x, 0 ≤ F P x ∧ F P x ≤ P.length) (z : WindingSeed K × WindingSeed K) :
    windingSum F z ≤ (K/2+1:ℕ) * (6*(K:ℝ)) := by
  have hlen : ((winding K z.2).length : ℝ) ≤ 3*(K:ℝ) := by
    exact_mod_cast winding_length_le K z.2
  unfold windingSum
  calc
    _ ≤ ∑ u ∈ Finset.range (K/2+1), (6*(K:ℝ)) := by
      apply Finset.sum_le_sum
      intro u hu
      let f := fun s => F (winding K z.2) (project K (windingBase K z.1 s))
      have hb (s : ℕ) : f s ≤ 3*(K:ℝ) := (hF _ _).2.trans hlen
      change (∑ s ∈ ({u,K-u} : Finset ℕ), f s) ≤ _
      by_cases h : u = K-u
      · rw [← h, Finset.insert_eq_of_mem (Finset.mem_singleton_self u), Finset.sum_singleton]
        linarith [hb u, (show (0:ℝ) ≤ K by positivity)]
      · rw [Finset.sum_pair h]
        linarith [hb u, hb (K-u)]
    _ = _ := by simp

theorem windingSum_root_le {K : ℕ} [NeZero K] (F : List (Cell K) → Cell K → ℝ)
    (hF : ∀ P x, 0 ≤ F P x) (D : ℝ) (hD : 0 ≤ D)
    (hgrid : ∀ P, (∑ v : TorusIndex K, F P (grid v)) ≤ P.length * D)
    (ω : Noise) (q : WindingSeed K) :
    (∑ v : Fin K × Fin K, windingSum F ((v,ω),q)) ≤ 12*(K:ℝ)*D := by
  have h := root_test_sum_le (F (winding K q)) (hF (winding K q)) ω
  calc
    _ ≤ 4 * ∑ v : TorusIndex K, F (winding K q) (grid v) := h
    _ ≤ 4 * ((winding K q).length * D) := mul_le_mul_of_nonneg_left (hgrid _) (by norm_num)
    _ ≤ 12*(K:ℝ)*D := by
      have hl : ((winding K q).length : ℝ) ≤ 3*(K:ℝ) := by
        exact_mod_cast winding_length_le K q
      nlinarith

theorem windingSum_mean {K : ℕ} [NeZero K] (F : List (Cell K) → Cell K → ℝ)
    (hF : ∀ P x, 0 ≤ F P x ∧ F P x ≤ P.length)
    (D d : ℝ) (hD : 0 ≤ D) (hd : 0 < d)
    (hgrid : ∀ P, (∑ v : TorusIndex K, F P (grid v)) ≤ P.length * D) :
    Integrable (fun z => windingSum F z / d) ((windingLaw K).prod (windingLaw K)) ∧
    (∫ z, windingSum F z / d ∂(windingLaw K).prod (windingLaw K)) ≤ (12*D/d)/(K:ℝ) := by
  have hi := integral_root_bound (fun z => windingSum F z / d)
    ((windingSum_measurable F).div_const d)
    (((K/2+1:ℕ):ℝ)*(6*(K:ℝ))/d) (12*(K:ℝ)*D/d)
    (fun z => by
      rw [abs_of_nonneg (div_nonneg (windingSum_nonneg F (fun P x => (hF P x).1) z) hd.le)]
      exact div_le_div_of_nonneg_right (windingSum_le F hF z) hd.le)
    (fun ω q => by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right
        (windingSum_root_le F (fun P x => (hF P x).1) D hD hgrid ω q) hd.le)
  refine ⟨hi.1, hi.2.trans_eq ?_⟩
  have hK : (K:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne K
  field_simp

theorem hardTest_bounds {K : ℕ} (r : ℕ) (P : List (Cell K)) (x : Cell K) :
    0 ≤ hardTest r P x ∧ hardTest r P x ≤ P.length := by
  constructor
  · exact Nat.cast_nonneg _
  · exact Nat.cast_le.mpr (List.length_filter_le (fun y => decide (dist x y ≤ r)) P)

theorem softTest_bounds {K : ℕ} (Rc : ℕ) (P : List (Cell K)) (x : Cell K) :
    0 ≤ softTest Rc P x ∧ softTest Rc P x ≤ P.length := by
  constructor
  · exact List.sum_nonneg (by intro a ha; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha; positivity)
  · calc
      _ ≤ (P.map (fun _ => (1:ℝ))).sum := by
        apply List.sum_le_sum
        intro y hy
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
      _ = _ := by simp

end SFLean.Full.W.RTW066
