module

public import SFLean.W.MGX045.Domain
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.MGX045

open SFLean.Full.Magnetic
open SFLean.Full.Defs

theorem magneticIntegrand_sub_first (p : Problem) (v w u : Jet p) :
    magneticIntegrand p (v - w) u =ᵐ[Operators.torusLaw p.N p.M]
      fun X => magneticIntegrand p v u X - magneticIntegrand p w u X := by
  have hs := Lp.coeFn_sub (Operators.scalar v) (Operators.scalar w)
  have hg : ∀ᵐ X ∂Operators.torusLaw p.N p.M, ∀ d : Paths.Direction p.N,
      Operators.gradient (v - w) d X =
        Operators.gradient v d X - Operators.gradient w d X :=
    ae_all_iff.mpr (fun d => Lp.coeFn_sub (Operators.gradient v d) (Operators.gradient w d))
  filter_upwards [hs, hg] with X hs hg
  change Operators.scalar (v - w) X =
    Operators.scalar v X - Operators.scalar w X at hs
  simp only [magneticIntegrand, hs, hg]
  have hd (d : Paths.Direction p.N) :
      star (-Complex.I * (Operators.gradient v d X - Operators.gradient w d X) -
        (coefficient p X d : ℂ) * (Operators.scalar v X - Operators.scalar w X)) *
          (-Complex.I * Operators.gradient u d X -
            (coefficient p X d : ℂ) * Operators.scalar u X) =
      star (-Complex.I * Operators.gradient v d X -
        (coefficient p X d : ℂ) * Operators.scalar v X) *
          (-Complex.I * Operators.gradient u d X -
            (coefficient p X d : ℂ) * Operators.scalar u X) -
      star (-Complex.I * Operators.gradient w d X -
        (coefficient p X d : ℂ) * Operators.scalar w X) *
          (-Complex.I * Operators.gradient u d X -
            (coefficient p X d : ℂ) * Operators.scalar u X) := by
    rw [show -Complex.I * (Operators.gradient v d X - Operators.gradient w d X) -
        (coefficient p X d : ℂ) * (Operators.scalar v X - Operators.scalar w X) =
        (-Complex.I * Operators.gradient v d X -
          (coefficient p X d : ℂ) * Operators.scalar v X) -
        (-Complex.I * Operators.gradient w d X -
          (coefficient p X d : ℂ) * Operators.scalar w X) by ring]
    rw [star_sub, sub_mul]
  simp_rw [hd]
  rw [Finset.sum_sub_distrib, star_sub]
  ring

theorem shiftedPair_sub_first (hint : N14IntegrabilityStatement)
    {p : Problem} (hp : Valid p) {v w u : Jet p}
    (hv : v ∈ formDomain p) (hw : w ∈ formDomain p) (hu : u ∈ formDomain p) :
    shiftedPair p (v - w) u = shiftedPair p v u - shiftedPair p w u := by
  have hi : magneticPair p (v - w) u = magneticPair p v u - magneticPair p w u := by
    unfold magneticPair
    rw [integral_congr_ae (magneticIntegrand_sub_first p v w u)]
    exact integral_sub (hint p hp v hv u hu) (hint p hp w hw u hu)
  unfold shiftedPair
  rw [hi]
  change magneticPair p v u - magneticPair p w u +
    ((shift p + 1 : ℝ) : ℂ) *
      inner ℂ (Operators.scalar v - Operators.scalar w) (Operators.scalar u) = _
  rw [inner_sub_left]
  ring

theorem shiftedPair_continuousOn (hint : N14IntegrabilityStatement)
    (hcoerc : N14CoercivityStatement) {p : Problem} (hp : Valid p)
    {u : Jet p} (hu : u ∈ formDomain p) :
    ContinuousOn (fun v => shiftedPair p v u) (formDomain p) := by
  obtain ⟨C, hC, _hlo, hup⟩ := hcoerc hint p hp
  have hLip : LipschitzOnWith ⟨C * ‖u‖, mul_nonneg hC.le (norm_nonneg u)⟩
      (fun v => shiftedPair p v u) (formDomain p) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    rw [dist_eq_norm, ← shiftedPair_sub_first hint hp hv hw hu]
    have hsub : v - w ∈ formDomain p := (domainSubmodule p).sub_mem hv hw
    calc
      ‖shiftedPair p (v - w) u‖ ≤ C * ‖v - w‖ * ‖u‖ := hup _ hsub u hu
      _ = (⟨C * ‖u‖, mul_nonneg hC.le (norm_nonneg u)⟩ : ℝ≥0) * dist v w := by
        rw [dist_eq_norm]
        change C * ‖v - w‖ * ‖u‖ = (C * ‖u‖) * ‖v - w‖
        ring
  exact hLip.continuousOn

theorem N15TestDensityStatement_holds :
    SFLean.Full.Magnetic.N15TestDensityStatement := by
  intro hgraph hint hcoerc hpair hlaplace hgen hsem p hp f
  obtain ⟨u, hu, hscalar⟩ := hgraph p hp f
  refine ⟨u, ⟨hu, ?_⟩, hscalar⟩
  have htest : Set.EqOn (fun v => shiftedPair p v u)
      (fun v => inner ℂ (Operators.scalar v) f) (smoothJets p) := by
    intro v hv
    obtain ⟨g, hg, rfl⟩ := smoothJet_eq_testJet hv
    change shiftedPair p (testJet p g) u = inner ℂ (Operators.scalar (testJet p g)) f
    rw [hpair hint p hp g hg u hu, hscalar]
    exact hlaplace hgen hsem p hp g hg f
  have hcont : Continuous (fun v : Jet p => inner ℂ (Operators.scalar v) f) :=
    ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Paths.Direction p.N) => Hilbert p)
      none).continuous).inner continuous_const
  exact htest.of_subset_closure (shiftedPair_continuousOn hint hcoerc hp.1 hu)
    hcont.continuousOn subset_closure (Subset.refl _)

end SFLean.Full.W.MGX045
