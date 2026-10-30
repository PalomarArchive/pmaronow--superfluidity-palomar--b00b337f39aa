module

public import SFLean.Statements.Skeleton.Nodes

@[expose] public section

noncomputable section
open MeasureTheory Filter Real
namespace SFLean.Skeleton

lemma rpow_quarter_mul {D : ℝ} (hD : 0 < D) : D ^ (1 / 4 : ℝ) * D ^ (3 / 4 : ℝ) = D := by
  rw [← rpow_add hD]; norm_num

/-- Step 7, the displayed consequences: for `D ≥ (2C_int M C_t)⁴` the group count satisfies
`D^{1/4}/(4C_int M C_t) ≤ m(D) ≤ D^{1/4}/(2C_int M C_t)`, hence `m ≥ 1`, `η_glob ≤ 1/2`, and,
if `D^{3/4} ≥ 1/(ℓ C_int C_t)`, `m M ≤ ℓ D / 2`. -/
theorem step7_groups {Cint M Ct ℓ D : ℝ} (hC : 0 < Cint) (hM : 0 < M) (hCt : 0 < Ct)
    (hℓ : 0 < ℓ) (hD : (2 * Cint * M * Ct) ^ 4 ≤ D)
    (hD34 : 1 / (ℓ * Cint * Ct) ≤ D ^ (3 / 4 : ℝ)) :
    let m : ℝ := mGroups Cint M Ct D
    D ^ (1 / 4 : ℝ) / (4 * Cint * M * Ct) ≤ m ∧ m ≤ D ^ (1 / 4 : ℝ) / (2 * Cint * M * Ct) ∧
      1 ≤ m ∧ Cint * m * M * Ct * D ^ (-(1 / 4) : ℝ) ≤ 1 / 2 ∧ m * M ≤ ℓ * D / 2 := by
  intro m
  have hB : 0 < 2 * Cint * M * Ct := by positivity
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  obtain ⟨x, hxe⟩ : ∃ x : ℝ, x = D ^ (1 / 4 : ℝ) / (2 * Cint * M * Ct) := ⟨_, rfl⟩
  have hmx : m = (⌊x⌋₊ : ℝ) := by simp only [m, mGroups, hxe]
  have hx : 1 ≤ x := by
    rw [hxe, le_div_iff₀ hB, one_mul]
    calc 2 * Cint * M * Ct = ((2 * Cint * M * Ct) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← rpow_mul hB.le]; norm_num
      _ ≤ D ^ (1 / 4 : ℝ) := by
          apply rpow_le_rpow (by positivity) _ (by norm_num)
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]; exact hD
  have hfl1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfl2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hm1 : (1 : ℝ) ≤ m := by
    have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    rw [hmx]; exact_mod_cast this
  have hmlo : x / 2 ≤ m := by rw [hmx]; linarith
  have hlo : D ^ (1 / 4 : ℝ) / (4 * Cint * M * Ct) ≤ m := by
    calc D ^ (1 / 4 : ℝ) / (4 * Cint * M * Ct) = x / 2 := by
          rw [hxe]; field_simp; try ring
      _ ≤ m := hmlo
  have hup : m ≤ x := by rw [hmx]; exact hfl1
  have hq : 0 < D ^ (1 / 4 : ℝ) := rpow_pos_of_pos hDpos _
  have hneg : D ^ (-(1 / 4) : ℝ) = (D ^ (1 / 4 : ℝ))⁻¹ := rpow_neg hDpos.le _
  refine ⟨hup.trans_eq' rfl |>.trans_eq hxe |> fun _ => hlo, hup.trans_eq hxe, hm1, ?_, ?_⟩
  · rw [hneg]
    have hm0 : 0 ≤ m := by linarith
    calc Cint * m * M * Ct * (D ^ (1 / 4 : ℝ))⁻¹ ≤ Cint * x * M * Ct * (D ^ (1 / 4 : ℝ))⁻¹ := by
          gcongr
      _ = 1 / 2 := by rw [hxe]; field_simp; try ring
  · have hmM : m * M ≤ D ^ (1 / 4 : ℝ) / (2 * Cint * Ct) := by
      calc m * M ≤ x * M := by gcongr
        _ = D ^ (1 / 4 : ℝ) / (2 * Cint * Ct) := by rw [hxe]; field_simp; try ring
    refine hmM.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h34 : 1 ≤ ℓ * Cint * Ct * D ^ (3 / 4 : ℝ) := by
      rw [div_le_iff₀ (by positivity)] at hD34; linarith
    have hmul := rpow_quarter_mul hDpos
    calc D ^ (1 / 4 : ℝ) = D ^ (1 / 4 : ℝ) * 1 := by ring
      _ ≤ D ^ (1 / 4 : ℝ) * (ℓ * Cint * Ct * D ^ (3 / 4 : ℝ)) := by gcongr
      _ = ℓ * Cint * Ct * (D ^ (1 / 4 : ℝ) * D ^ (3 / 4 : ℝ)) := by ring
      _ = ℓ * D / 2 * (2 * Cint * Ct) := by rw [hmul]; ring


/-- The floor and cell budget node. -/
theorem node_groups_arithmetic : NodeGroupsArithmeticStatement := @step7_groups

end SFLean.Skeleton
