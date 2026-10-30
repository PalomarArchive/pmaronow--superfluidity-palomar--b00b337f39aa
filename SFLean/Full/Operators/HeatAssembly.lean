module

public import SFLean.Full.Operators.FormAssembly

@[expose] public section

/-! Heat bounds are assembled from explicit free spectra and affine form comparison. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

theorem torusHeatTrace
    (hcore : TorusClosedFormsStatement) (hspec : TorusMinmaxSpectrumStatement)
    (henum : FreeTorusEnumerationStatement) (hlevel : TorusFreeLevelComparisonStatement)
    (hmajor : TorusHeatMajorantStatement) (hgauss : GaussianLatticeHeatStatement)
    (hcomp : TorusTwistComparisonStatement) (htwist : TorusTwistedHeatComparisonStatement)
    (hpos : ∀ N L, PositiveHeatStatement (J := TorusJet N L) (H := TorusL2 N L))
    (hweight : ∀ N L, WeightedHeatFinitenessStatement
      (J := TorusJet N L) (H := TorusL2 N L)) : TorusHeatTraceStatement := by
  intro N hN L a ha hne ϑ t ht
  obtain ⟨u, hfinite, hu⟩ := hspec N hN L a ha hne ϑ
  have hfiniteHeat : ∀ s : ℝ, 0 < s →
      heatSum scalar (torusFormDomain N L a) (twisted ϑ) s ≠ ⊤ := by
    intro s hs
    have hbase : heatSum scalar (torusFormDomain N L a) kinetic (s / 2) ≠ ⊤ :=
      ne_top_of_le_ne_top (hgauss.1 N L (s / 2) (by linarith))
        (hmajor henum hlevel N hN L a (s / 2) (by linarith))
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbase)
      (htwist hcomp N L a ϑ s hs)
  have hlo : ∃ c : ℝ, ∀ k,
      c ≤ (minmax scalar (torusFormDomain N L a) (twisted ϑ) k).toReal :=
    ⟨0, eigenfamily_lowerBound _ _ _ _ u 0 (hcore N L a ϑ).2 hu
      (fun v _ => by simpa using twisted_nonnegative ϑ v)⟩
  exact ⟨hpos N L _ _ _ hfinite t, hfiniteHeat t ht,
    fun m => hweight N L _ _ _ hfinite hlo hfiniteHeat m t ht⟩

theorem containerHeatTrace
    (hcore : ContainerClosedFormsStatement) (hspec : ContainerMinmaxSpectrumStatement)
    (hcube : ContainingCubeStatement) (henum : FreeCubeEnumerationStatement)
    (hlevel : CubeFreeLevelComparisonStatement) (hmono : ContainerDomainMonotonicityStatement)
    (hmajor : ContainerHeatMajorantStatement) (hgauss : GaussianLatticeHeatStatement)
    (hangular : ContainerAngularBoundStatement) (hrotation : ContainerRotatingHeatComparisonStatement)
    (hpos : ∀ N, PositiveHeatStatement (J := ContainerJet N) (H := ContainerL2 N))
    (hweight : ∀ N, WeightedHeatFinitenessStatement
      (J := ContainerJet N) (H := ContainerL2 N)) : ContainerHeatTraceStatement := by
  intro N hN U a hopen hb ha hne n center hn ω t ht
  obtain ⟨u, hfinite, hu⟩ := hspec N hN U a hopen hb ha hne n center hn ω
  obtain ⟨R, hR, hU⟩ := hcube U hb
  have hRadius : ∃ S : ℝ, 0 ≤ S ∧ ∀ x ∈ U, ‖x - center‖ ≤ S := by
    obtain ⟨S, hS⟩ := hb.exists_norm_le
    refine ⟨max (S + ‖center‖) 0, le_max_right _ _, ?_⟩
    intro x hx
    calc
      ‖x - center‖ ≤ ‖x‖ + ‖center‖ := norm_sub_le x center
      _ ≤ S + ‖center‖ := by linarith [hS x hx]
      _ ≤ max (S + ‖center‖) 0 := le_max_left _ _
  obtain ⟨S, hS, hUS⟩ := hRadius
  have hfiniteHeat : ∀ s : ℝ, 0 < s →
      heatSum scalar (containerFormDomain N U a) (rotating n center ω) s ≠ ⊤ := by
    intro s hs
    have hbase : heatSum scalar (containerFormDomain N U a) kinetic (s / 2) ≠ ⊤ :=
      ne_top_of_le_ne_top (hgauss.2 N R (s / 2) hR (by linarith))
        (hmajor henum hlevel hmono N hN U a R (s / 2) hR hU (by linarith))
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbase)
      (hrotation hangular N U a n center S ω s hS hn hUS hs)
  obtain ⟨c, hc⟩ := closedForm_lowerBound _ _ ((hcore N U a hopen hb).2 n center hn ω).1
  have hlo : ∃ c : ℝ, ∀ k,
      c ≤ (minmax scalar (containerFormDomain N U a) (rotating n center ω) k).toReal :=
    ⟨c, eigenfamily_lowerBound _ _ _ _ u c
      ((hcore N U a hopen hb).2 n center hn ω).2 hu hc⟩
  exact ⟨hpos N _ _ _ hfinite t, hfiniteHeat t ht,
    fun m => hweight N _ _ _ hfinite hlo hfiniteHeat m t ht⟩

end SFLean.Full.Operators
