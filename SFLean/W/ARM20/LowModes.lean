module

public import SFLean.Full.Contrib.ARM.Insertion
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Fintype.Pi

@[expose] public section

noncomputable section

open scoped BigOperators

namespace SFLean.Full.W.ARM20

open SFLean.Full.Thermal.Energy

def modeSide (L : SFLean.Full.Defs.Paths.Length) : ℕ :=
  ⌊L.val / 16⌋₊ + 1

def fourierMode (L : SFLean.Full.Defs.Paths.Length)
    (n : Fin 3 → Fin (modeSide L)) : Point :=
  fun c => 2 * Real.pi * ((n c).val : ℝ) / L.val

def lowModes (L : SFLean.Full.Defs.Paths.Length) : Finset Point :=
  (Finset.univ : Finset (Fin 3 → Fin (modeSide L))).image (fourierMode L)

theorem fourierMode_injective (L : SFLean.Full.Defs.Paths.Length) :
    Function.Injective (fourierMode L) := by
  intro n m h
  funext c
  apply Fin.ext
  have hc := congrFun h c
  change 2 * Real.pi * ((n c).val : ℝ) / L.val =
    2 * Real.pi * ((m c).val : ℝ) / L.val at hc
  have hL : L.val ≠ 0 := ne_of_gt L.property
  have hp : 2 * Real.pi ≠ 0 := ne_of_gt (mul_pos (by norm_num) Real.pi_pos)
  have hn : ((n c).val : ℝ) = ((m c).val : ℝ) :=
    mul_left_cancel₀ hp ((div_left_inj' hL).mp hc)
  exact_mod_cast hn

theorem lowModes_card (L : SFLean.Full.Defs.Paths.Length) :
    (lowModes L).card = modeSide L ^ 3 := by
  classical
  rw [lowModes, Finset.card_image_of_injective _ (fourierMode_injective L)]
  simp

theorem fourierMode_coordinate (L : SFLean.Full.Defs.Paths.Length)
    (n : Fin 3 → Fin (modeSide L)) (c : Fin 3) :
    0 ≤ fourierMode L n c ∧ fourierMode L n c ≤ 1 / 2 := by
  have hn0 : (0 : ℝ) ≤ (n c).val := Nat.cast_nonneg _
  have hn : ((n c).val : ℝ) ≤ L.val / 16 := by
    have hi : (n c).val ≤ ⌊L.val / 16⌋₊ := Nat.le_of_lt_succ (n c).isLt
    exact (Nat.cast_le.mpr hi).trans
      (Nat.floor_le (div_nonneg L.property.le (by norm_num)))
  change 0 ≤ 2 * Real.pi * ((n c).val : ℝ) / L.val ∧
    2 * Real.pi * ((n c).val : ℝ) / L.val ≤ 1 / 2
  constructor
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hn0)
      L.property.le
  · apply (div_le_iff₀ L.property).mpr
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    nlinarith

theorem lowModes_lattice (L : SFLean.Full.Defs.Paths.Length) :
    SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2 (.torus L) (lowModes L) := by
  refine ⟨L.val, L.property, rfl, ?_⟩
  intro k hk
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hk
  constructor
  · have hs (c : Fin 3) : (fourierMode L n c) ^ 2 ≤ (1 / 4 : ℝ) := by
      obtain ⟨h0, h1⟩ := fourierMode_coordinate L n c
      nlinarith
    calc
      ∑ c : Fin 3, (fourierMode L n c) ^ 2 ≤ ∑ _c : Fin 3, (1 / 4 : ℝ) :=
        Finset.sum_le_sum (fun c _ => hs c)
      _ ≤ 1 := by norm_num
  · refine ⟨fun c => ((n c).val : ℤ), ?_⟩
    intro c
    simp [fourierMode]

theorem lowModes_card_lower (L : SFLean.Full.Defs.Paths.Length) :
    (1 / 4096 : ℝ) * size (.torus L) ≤ ((lowModes L).card : ℝ) := by
  have hs : L.val / 16 ≤ (modeSide L : ℝ) := by
    simpa [modeSide] using (Nat.lt_floor_add_one (L.val / 16)).le
  have hc := pow_le_pow_left₀
    (div_nonneg L.property.le (by norm_num) : (0 : ℝ) ≤ L.val / 16) hs 3
  rw [lowModes_card, Nat.cast_pow]
  change (1 / 4096 : ℝ) * L.val ^ 3 ≤ (modeSide L : ℝ) ^ 3
  nlinarith

theorem LowModesStatement_holds : SFLean.Full.Contrib.ARM.LowModesStatement := by
  refine ⟨1 / 4096, by norm_num, ?_⟩
  intro L _
  exact ⟨lowModes L, lowModes_lattice L, lowModes_card_lower L⟩

end SFLean.Full.W.ARM20
