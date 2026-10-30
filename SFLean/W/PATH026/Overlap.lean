module

public import SFLean.Full.Winding.KernelNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.PATH026

open SFLean.Full.Defs.Paths SFLean.Full.Winding

/-- Common translations preserve the strict hard-core configuration domain. -/
theorem translate_mem_allowed (N : ℕ) (L : Length) (a : ℝ) (v : R3)
    (X : Configuration N L) (hX : X ∈ allowed N L a) :
    translate N L v X ∈ allowed N L a := by
  intro i j hij
  simpa only [torusDistance, translate, dist_add_right] using hX i j hij

/-- A common translation is reversed by translation by the negative vector. -/
theorem translate_neg_cancel (N : ℕ) (L : Length) (v : R3)
    (X : Configuration N L) : translate N L v (translate N L (-v) X) = X := by
  ext i c
  simp [translate]

/-- Reversal descends from the killed kernel through the permutation average. -/
theorem symmetrizedKernel_symmetry (hsymm : TorusKilledSymmetryStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (X Y : Configuration N L) :
    symmetrizedKernel N L a β X Y = symmetrizedKernel N L a β Y X := by
  classical
  unfold symmetrizedKernel
  apply congrArg ((N.factorial : ℝ≥0∞)⁻¹ * ·)
  refine Fintype.sum_equiv (Equiv.symmEquiv (Fin N) (Fin N)) _ _ ?_
  intro π
  change killedKernel N L a β X (fun i => Y (π i)) =
    killedKernel N L a β Y (fun i => X (π.symm i))
  calc
    _ = killedKernel N L a β (fun i => Y (π i)) X :=
      (hsymm N L a β X (fun i => Y (π i))).1
    _ = killedKernel N L a β (fun i => Y (π (π.symm i)))
        (fun i => X (π.symm i)) :=
      ((hsymm N L a β (fun i => Y (π i)) X).2 π.symm).symm
    _ = _ := by simp only [Equiv.apply_symm_apply]

/-- The two overlap identities from the stated kernel prerequisites. -/
theorem OverlapFactorizationStatement_holds :
    SFLean.Full.Winding.OverlapFactorizationStatement := by
  intro hjoint hrep hdom hsplit hkilled hsymm hboson htrans hdiag N L a β _hstd
  have hhalf : addDuration (halfDuration β) (halfDuration β) = β := by
    apply Subtype.ext
    change β.val / 2 + β.val / 2 = β.val
    ring
  have hck (X Z : Configuration N L) (hX : X ∈ allowed N L a)
      (hZ : Z ∈ allowed N L a) :
      (∫⁻ Y in allowed N L a, halfKernel N L a β X Y * halfKernel N L a β Y Z
        ∂torusLebesgue N L) = symmetrizedKernel N L a β X Z := by
    simpa only [halfKernel, hhalf] using
      hboson hjoint hrep hdom hsplit hkilled hsymm N L a
        (halfDuration β) (halfDuration β) X Z hX hZ
  have hrev (X Y : Configuration N L) :
      halfKernel N L a β X Y = halfKernel N L a β Y X :=
    symmetrizedKernel_symmetry hsymm N L a (halfDuration β) X Y
  have htr (v : R3) (X Y : Configuration N L) :
      halfKernel N L a β X (translate N L v Y) =
        halfKernel N L a β Y (translate N L (-v) X) := by
    rw [hrev X (translate N L v Y)]
    simpa only [halfKernel, translate_neg_cancel] using
      htrans hrep N L a (halfDuration β) v Y (translate N L (-v) X)
  constructor
  · intro v
    unfold overlap
    apply setLIntegral_congr_fun (hdom.1 N L a).1.measurableSet
    intro X hX
    calc
      _ = ∫⁻ Y in allowed N L a,
          halfKernel N L a β X Y * halfKernel N L a β Y (translate N L (-v) X)
          ∂torusLebesgue N L :=
        (hck X (translate N L (-v) X) hX (translate_mem_allowed N L a (-v) X hX)).symm
      _ = _ := by
        apply lintegral_congr
        intro Y
        rw [htr v X Y]
  · rw [hdiag hjoint hrep hdom N L a β]
    apply setLIntegral_congr_fun (hdom.1 N L a).1.measurableSet
    intro X hX
    calc
      _ = ∫⁻ Y in allowed N L a,
          halfKernel N L a β X Y * halfKernel N L a β Y X ∂torusLebesgue N L := by
        apply lintegral_congr
        intro Y
        rw [pow_two, hrev Y X]
      _ = _ := hck X X hX hX

end SFLean.Full.W.PATH026
