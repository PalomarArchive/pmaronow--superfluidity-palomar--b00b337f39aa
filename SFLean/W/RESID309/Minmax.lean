module

public import SFLean.W.OPW043.MinmaxComparison
public import SFLean.W.OPW037.ContainerHeatMajorant
public import SFLean.W.OPW038.HeatComparison
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

noncomputable section
open Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.RESID309
open SFLean.Full.Operators

variable {J H : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
  [NormedAddCommGroup H]

/-- This monotonicity allows infinite levels and empty variational classes. -/
theorem minmax_monotone (s : J → H) (D : Set J) (q : J → ℝ) :
    Monotone (minmax s D q) := by
  intro k l hkl
  apply le_sInf
  rintro r ⟨E, hE, hdim, hED, rfl⟩
  let : FiniteDimensional ℂ E := hE
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank
    (R := ℂ) (M := E) (n := k + 1) (by omega)
  let w : Fin (k + 1) → J := fun i => v i
  have hw : LinearIndependent ℂ w := hv.map' E.subtype (by simp)
  let V : Submodule ℂ J := Submodule.span ℂ (range w)
  have hV : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ (finite_range w)
  have hVdim : Module.finrank ℂ V = k + 1 := by
    simpa only [V, Fintype.card_fin] using finrank_span_eq_card hw
  have hVE : V ≤ E := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (v i).property)
  have hfirst : minmax s D q k ≤ levelSup s q V :=
    sInf_le ⟨V, hV, hVdim, fun _ hz => hED (hVE hz), rfl⟩
  refine hfirst.trans ?_
  apply sSup_le
  rintro r ⟨z, hz, hn, rfl⟩
  exact le_sSup ⟨z, hVE hz, hn, rfl⟩

variable [NormedSpace ℂ H]

theorem minmax_nonneg (s : J →ₗ[ℂ] H) (D : Set J) (q : J → ℝ)
    (hi : Set.InjOn s D) (hq : ∀ z ∈ D, 0 ≤ q z) (k : ℕ) :
    (0 : EReal) ≤ minmax s D q k := by
  exact OPW043.minmax_ge_of_finite_coordinates s D q k 0 0 hi
    (fun z hz _ => by simpa using hq z hz)

end SFLean.Full.W.RESID309
