module

public import SFLean.Full.Winding.KernelNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.PATH028
open SFLean.Full.Defs.Paths SFLean.Full.Winding

theorem translate_zero (N : ℕ) (L : Length) (X : Configuration N L) :
    translate N L 0 X = X := by
  ext i c
  simp [translate]

theorem translate_lattice (N : ℕ) (L : Length) (k : Fin 3 → ℤ)
    (X : Configuration N L) : translate N L (L.val • integerVector k) X = X := by
  ext i c
  change X i c + ((L.val * (k c : ℝ) : ℝ) : AddCircle L.val) = X i c
  have hz : ((L.val * (k c : ℝ) : ℝ) : AddCircle L.val) = 0 :=
    (AddCircle.coe_eq_zero_iff _).2 ⟨k c, by simp [zsmul_eq_mul, mul_comm]⟩
  rw [hz, add_zero]

theorem translate_neg_lattice (N : ℕ) (L : Length) (v : R3)
    (hv : latticeShift L v) (X : Configuration N L) : translate N L (-v) X = X := by
  obtain ⟨k, rfl⟩ := hv
  have hk : -(L.val • integerVector k) = L.val • integerVector (-k) := by
    ext c
    simp [integerVector]
  rw [hk]
  exact translate_lattice N L (-k) X

theorem OverlapLatticeStatement_holds : OverlapLatticeStatement := by
  intro hdiag hjoint hrep hdom N L a β
  have hd := hdiag hjoint hrep hdom N L a β
  constructor
  · simpa only [overlap, neg_zero, translate_zero] using hd.symm
  · intro v hv
    simpa only [overlap, translate_neg_lattice N L v hv] using hd.symm

end SFLean.Full.W.PATH028
