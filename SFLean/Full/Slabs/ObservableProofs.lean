module

public import SFLean.Full.Slabs.AreaRefinements

@[expose] public section

/-! Scalar projections and coordinate maps need no further analytic input. -/
noncomputable section
open MeasureTheory
namespace SFLean.Full.Slabs
open SFLean.Full.Defs.Paths
variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

theorem scalar_moments_at (G : Gas N X) (β δ : Duration) (v : R3)
    (hL2 : ∀ j : Fin (slabCount β δ),
      MemLp (fun w => G.piece (w.2 j)) 2 (decomposedLaw G β δ)) :
    (∀ j : Fin (fullCount β δ),
      MemLp (fun w => scalarPiece G v (fullPiece β δ j w)) 2 (decomposedLaw G β δ)) ∧
    MemLp (fun w => scalarRemainder G v (w.1, remainderPiece β δ w)) 2 (decomposedLaw G β δ) := by
  constructor
  · intro j
    exact (hL2 (fullIndex β δ j)).const_inner v
  · by_cases hr : 0 < remainder β δ
    · simpa [scalarRemainder, remainderPiece, hr, scalarPiece] using
        (hL2 ⟨fullCount β δ, by simp [slabCount, hr]⟩).const_inner v
    · simpa [scalarRemainder, remainderPiece, hr] using
        (MemLp.zero : MemLp (fun _ : Decomposed N X β δ => (0 : ℝ)) 2 (decomposedLaw G β δ))

theorem scalar_moment_node : ScalarMomentNodeStatement := by
  intro hL2
  constructor
  · intro N L a hs β δ hlt v
    exact scalar_moments_at _ β δ v (hL2.1 N L a hs β δ hlt.le)
  · intro N L a Ω x₀ hs β δ hlt v
    exact scalar_moments_at _ β δ v (hL2.2 N L a Ω x₀ hs β δ hlt.le)

theorem coordinates_at (G : Gas N X) (hpiece : Measurable G.piece) (β δ : Duration) :
    (∀ j : Fin (fullCount β δ), Measurable (fullPiece (N := N) (X := X) β δ j)) ∧
    Measurable (remainderPiece (N := N) (X := X) β δ) ∧
    (∀ j : Fin (fullCount β δ), Measurable (fullCuts (N := N) (X := X) β δ j)) ∧
    ∀ v : R3, Measurable (scalarPiece G v) ∧ Measurable (scalarRemainder (β := β) (δ := δ) G v) := by
  have hfull : ∀ j : Fin (fullCount β δ), Measurable (fullPiece (N := N) (X := X) β δ j) :=
    fun j => (measurable_pi_apply (fullIndex β δ j)).comp measurable_snd
  refine ⟨hfull, ?_, ?_, ?_⟩
  · unfold remainderPiece
    split_ifs
    · exact measurable_inr.comp ((measurable_pi_apply _).comp measurable_snd)
    · exact measurable_const
  · intro j
    exact (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  · intro v
    have hi : Continuous (fun x : R3 => inner ℝ v x) := by fun_prop
    have hs : Measurable (scalarPiece G v) := hi.measurable.comp hpiece
    refine ⟨hs, ?_⟩
    have hsum : Measurable (fun z : Unit ⊕ Slab N X =>
        match z with | .inl _ => (0 : ℝ) | .inr d => scalarPiece G v d) := by
      apply measurable_fun_sum
      · exact measurable_const
      · exact hs
    exact hsum.comp measurable_snd

theorem coordinate_node : CoordinateNodeStatement := by
  intro hpiece
  constructor
  · intro N L a hs β δ _
    exact coordinates_at _ (hpiece.1 N L a hs) β δ
  · intro N L a Ω x₀ hs β δ _
    exact coordinates_at _ (hpiece.2 N L a Ω x₀ hs) β δ

end SFLean.Full.Slabs
