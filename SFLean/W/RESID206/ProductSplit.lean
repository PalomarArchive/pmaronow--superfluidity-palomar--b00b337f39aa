module

public import SFLean.Full.Contrib.ACAL21.Coordinates
public import SFLean.W.THW008.Coordinates
public import SFLean.W.RESID15.ProductVectors
public import SFLean.W.AFD25.GramSpectral

@[expose] public section

noncomputable section
open Classical MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID206
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.ACAL21

/-- Pull a configuration vector back to its two coordinate blocks. -/
def splitVector (g : Geometry) (i k : ℕ) :
    Scalar g (i+k) →ₗᵢ[ℂ] Lp ℂ 2 ((configLaw g i).prod (configLaw g k)) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (THW008.append_measurePreserving g i k)

theorem splitVector_coe {g : Geometry} {i k : ℕ} (u : Scalar g (i+k)) :
    splitVector g i k u =ᵐ[(configLaw g i).prod (configLaw g k)]
      fun Z => u (Fin.append Z.1 Z.2) :=
  Lp.coeFn_compMeasurePreserving u (THW008.append_measurePreserving g i k)

theorem productRule_vector {g : Geometry} {i : ℕ} {I J : Type}
    [SigmaFinite (configLaw g 1)]
    (a : HilbertBasis I ℂ (Scalar g i)) (b : HilbertBasis J ℂ (Scalar g 1))
    (c : HilbertBasis (I × J) ℂ (Scalar g (i+1))) (hc : ProductRule a b c)
    (x : I) (z : J) :
    splitVector g i 1 (c (x,z)) =
      RESID15.productVector (configLaw g i) (configLaw g 1) (a x) (b z) := by
  have := THW008.configLaw_sigmaFinite g i
  have := THW008.configLaw_sigmaFinite g 1
  apply Lp.ext
  exact (splitVector_coe (c (x,z))).trans ((hc (x,z)).trans
    (RESID15.productVector_coe (configLaw g i) (configLaw g 1) (a x) (b z)).symm)

/-- The weighted spectral vectors have a common full-measure representative identity. -/
theorem densityVectors_coe {g : Geometry} {j : ℕ} (σ : State g j) :
    ∀ᵐ X ∂configLaw g j, ∀ n,
      AFD25.densityVectors σ n X =
        (Real.sqrt (σ.weight n) : ℂ) * (σ.vector n).1 X := by
  apply ae_all_iff.mpr
  intro n
  exact Lp.coeFn_smul (Real.sqrt (σ.weight n) : ℂ) (σ.vector n).1

/-- The spectral Gram contraction is valid on the shared discarded coordinate. -/
theorem split_density_kernel {g : Geometry} {i : ℕ} {σ : State g (i+1)}
    (hσ : spectralStateValid σ) :
    ∀ᵐ X ∂configLaw g i, ∀ᵐ Y ∂configLaw g i, ∀ᵐ Z ∂configLaw g 1,
      (∑' n, AFD25.densityVectors σ n (Fin.append X Z) *
        star (AFD25.densityVectors σ n (Fin.append Y Z))) =
      stateKernel σ (Fin.append X Z) (Fin.append Y Z) := by
  have := THW008.configLaw_sigmaFinite g i
  have := THW008.configLaw_sigmaFinite g 1
  have hp := (THW008.append_measurePreserving g i 1).quasiMeasurePreserving.ae
    (densityVectors_coe σ)
  have hxy := Measure.ae_ae_of_ae_prod hp
  filter_upwards [hxy] with X hX
  filter_upwards [hxy] with Y hY
  filter_upwards [hX, hY] with Z hXZ hYZ
  apply tsum_congr
  intro n
  rw [hXZ n, hYZ n, star_mul]
  have hr (t : ℝ) : star (t : ℂ) = (t : ℂ) := by simp
  rw [hr]
  have hs : (Real.sqrt (σ.weight n) : ℂ) ^ 2 = (σ.weight n : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hσ.1 n)
  change _ = (σ.weight n : ℂ) * (σ.vector n).1 (Fin.append X Z) *
    star ((σ.vector n).1 (Fin.append Y Z))
  calc
    _ = (Real.sqrt (σ.weight n) : ℂ) ^ 2 *
        (σ.vector n).1 (Fin.append X Z) * star ((σ.vector n).1 (Fin.append Y Z)) := by ring
    _ = _ := by rw [hs]

/-- The cast in one-coordinate retention reduces to ordinary concatenation. -/
theorem coordinateMarginal_append {g : Geometry} {i : ℕ}
    {σ : State g (i+1)} {ρ : State g i}
    (h : coordinateMarginal (Nat.le_add_right i 1) σ ρ) :
    ∀ᵐ X ∂configLaw g i, ∀ᵐ Y ∂configLaw g i,
      stateKernel ρ X Y = ∫ Z : Config 1,
        stateKernel σ (Fin.append X Z) (Fin.append Y Z) ∂configLaw g 1 := by
  have aux (k : ℕ) (he : i+k = i+1) (hk : k = 1)
      (hh : ∀ᵐ X ∂configLaw g i, ∀ᵐ Y ∂configLaw g i,
        stateKernel ρ X Y = ∫ Z : Config k,
          stateKernel σ (Fin.append X Z ∘ Fin.cast he.symm)
            (Fin.append Y Z ∘ Fin.cast he.symm) ∂configLaw g k) :
      ∀ᵐ X ∂configLaw g i, ∀ᵐ Y ∂configLaw g i,
        stateKernel ρ X Y = ∫ Z : Config 1,
          stateKernel σ (Fin.append X Z) (Fin.append Y Z) ∂configLaw g 1 := by
    subst k
    simpa only [Fin.cast_refl, Function.comp_id] using hh
  exact aux (i+1-i) (Nat.add_sub_of_le (Nat.le_add_right i 1))
    (Nat.add_sub_cancel_left i 1) (h.mono (fun X hX => hX.mono (fun Y hY => hY.2)))

end SFLean.Full.W.RESID206
