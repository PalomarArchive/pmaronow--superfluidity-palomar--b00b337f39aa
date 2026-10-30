module

public import SFLean.W.RTW052.SkeletonWeights

@[expose] public section

noncomputable section
open scoped BigOperators Classical
open SFLean.Full.Routes
namespace SFLean.Full.W.RTW052

def summationConstant (Rc : ℕ) : ℝ :=
  (lineMass (3*Rc))^2 * (68 * lineMass (3*Rc))

lemma summationConstant_nonneg (Rc : ℕ) : 0 ≤ summationConstant Rc :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (lineMass_nonneg _))

lemma transverse_cast_injective (K : ℕ) (hK : 0 < K) :
    Function.Injective (fun w : Fin 2 → Fin K => fun j => ((w j).val : ZMod K)) := by
  have : NeZero K := ⟨Nat.ne_of_gt hK⟩
  intro u v h
  funext j
  apply Fin.ext
  have hv := congrArg (fun w : Fin 2 → ZMod K => (w j).val) h
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (u j).isLt,
    Nat.mod_eq_of_lt (v j).isLt] using hv

lemma winding_soft_sum_le (Rc : ℕ) (hRc : 1 ≤ Rc) (K : ℕ) (hK : 20 ≤ K)
    (ω : WindingSeed K) (t : ZMod K) :
    (∑ w : Fin 2 → Fin K, softTest Rc (winding K ω)
      ⟨![t, ((w 0).val : ZMod K), ((w 1).val : ZMod K)]⟩) ≤ summationConstant Rc := by
  let e : (Fin 2 → Fin K) → (Fin 2 → ZMod K) := fun w j => ((w j).val : ZMod K)
  let F := Finset.univ.image e
  have hinj : Set.InjOn e (Finset.univ : Finset (Fin 2 → Fin K)) :=
    (transverse_cast_injective K (by omega)).injOn
  have hweight : coordinateWeight (3*Rc) t (winding K ω) ≤ 68 * lineMass (3*Rc) := by
    have ha : (0 : ℝ) < 3*Rc := by positivity
    have h := winding_coordinateWeight_le ha K hK ω t
    have hg := lineMass_nonneg ((3 : ℝ)*Rc)
    linarith
  calc
    _ = ∑ w ∈ F, softTest Rc (winding K ω) (plane t w) := by
      rw [Finset.sum_image hinj]
      rfl
    _ ≤ (lineMass (3*Rc))^2 * coordinateWeight (3*Rc) t (winding K ω) :=
      sum_softTest_le Rc hRc F t _
    _ ≤ _ := mul_le_mul_of_nonneg_left hweight (sq_nonneg _)

lemma softTest_nonneg {K : ℕ} (Rc : ℕ) (P : List (Cell K)) (z : Cell K) :
    0 ≤ softTest Rc P z := by
  unfold softTest
  apply List.sum_nonneg
  intro u hu
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
  exact (Real.exp_pos _).le

lemma area_soft_finite_sum_le (Rc : ℕ) (hRc : 1 ≤ Rc)
    (H : ℕ) (x : Vertex) (ω : AreaSeed H) (t : ℤ) (F : Finset (Fin 2 → ℤ)) :
    (∑ w ∈ F, softTest Rc (polygon H x ω) (ofInt ![t, w 0, w 1])) ≤
      summationConstant Rc := by
  have ha : (0 : ℝ) < 3*Rc := by positivity
  exact (sum_softTest_le (K := 0) Rc hRc F t (polygon H x ω)).trans
    (mul_le_mul_of_nonneg_left (area_coordinateWeight_le ha H x ω t) (sq_nonneg _))

theorem SoftTestSummationStatement_holds : SFLean.Full.Routes.SoftTestSummationStatement := by
  intro Rc hRc
  refine ⟨summationConstant Rc, summationConstant_nonneg Rc, ?_, ?_⟩
  · intro K hK ω t
    exact winding_soft_sum_le Rc hRc K hK ω t
  · intro H hH x ω t
    have hn : 0 ≤ (fun w : Fin 2 → ℤ => softTest Rc (polygon H x ω)
        (ofInt ![t, w 0, w 1])) := fun w => softTest_nonneg Rc _ _
    have hb := area_soft_finite_sum_le Rc hRc H x ω t
    exact ⟨summable_of_sum_le hn hb, Real.tsum_le_of_sum_le hn hb⟩

end SFLean.Full.W.RTW052
