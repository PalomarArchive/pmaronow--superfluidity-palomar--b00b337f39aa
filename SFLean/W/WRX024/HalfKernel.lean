module

public import SFLean.Full.Response.PathTraceNodes
public import SFLean.W.PATH008.KernelMeasurable
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH024.Diagonal
public import SFLean.W.PATH012.Kernel

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.WRX024
open SFLean.Full.Response SFLean.Full.Operators SFLean.Full.Defs

theorem allowed_permute_iff (N : ℕ) (L : Length) (a : ℝ)
    (Y : Configuration N L) (π : Equiv.Perm (Fin N)) :
    (fun i => Y (π i)) ∈ Paths.allowed N L a ↔ Y ∈ Paths.allowed N L a := by
  constructor
  · intro h i j hij
    simpa using h (π.symm i) (π.symm j) (π.symm.injective.ne hij)
  · intro h i j hij
    exact h (π i) (π j) (π.injective.ne hij)

theorem halfKernel_zero_outside (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X Y : Configuration N L)
    (h : X ∉ Paths.allowed N L a ∨ Y ∉ Paths.allowed N L a) :
    Winding.halfKernel N L a β X Y = 0 := by
  unfold Winding.halfKernel Paths.symmetrizedKernel
  suffices hs : ∀ π : Equiv.Perm (Fin N),
      Paths.killedKernel N L a (Paths.halfDuration β) X (fun i => Y (π i)) = 0 by
    simp [hs]
  intro π
  rcases h with hx | hy
  · unfold Paths.killedKernel
    apply SFLean.Full.W.PATH024.torusBridge_zero_outside
      Paths.OAIBridge.euclidean_endpoint SFLean.Full.W.PATH013.DomainMeasurableStatement_holds
    simpa only [SFLean.Full.W.PATH024.project_representative] using hx
  · apply SFLean.Full.W.PATH012.killedKernel_zero_of_endpoint
      SFLean.Full.W.PATH013.DomainMeasurableStatement_holds
    exact fun hp => hy ((allowed_permute_iff N L a Y π).1 hp)

theorem halfKernel_measurable (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration) :
    Measurable (fun z : Configuration N L × Configuration N L =>
      Winding.halfKernel N L a β z.1 z.2) :=
  SFLean.Full.W.PATH024.measurable_symmetrizedKernel
    SFLean.Full.W.PATH008.EuclideanKernelMeasurableStatement_holds
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds N L a (Paths.halfDuration β)

theorem halfKernel_square_integral (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (hfactor : Winding.OverlapFactorization N L a β) :
    (∫⁻ z : Configuration N L × Configuration N L,
      Winding.halfKernel N L a β z.1 z.2 ^ 2
      ∂((Paths.torusLebesgue N L).prod (Paths.torusLebesgue N L))) =
      Paths.partition N L a β := by
  let : IsFiniteMeasure (Paths.startLaw N L) :=
    ⟨SFLean.Full.W.PATH024.startLaw_finite N L⟩
  let : IsFiniteMeasure (Paths.torusLebesgue N L) := by
    unfold Paths.torusLebesgue
    infer_instance
  let f := fun z : Configuration N L × Configuration N L =>
    Winding.halfKernel N L a β z.1 z.2 ^ 2
  have hs : Function.support f ⊆ Paths.allowed N L a ×ˢ Paths.allowed N L a := by
    intro z hz
    by_contra hn
    have hh : z.1 ∉ Paths.allowed N L a ∨ z.2 ∉ Paths.allowed N L a := by
      simpa only [Set.mem_prod, not_and_or] using hn
    exact hz (by simp only [f, halfKernel_zero_outside N L a β z.1 z.2 hh, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true])
  calc
    (∫⁻ z, f z ∂((Paths.torusLebesgue N L).prod (Paths.torusLebesgue N L))) =
        ∫⁻ z in Paths.allowed N L a ×ˢ Paths.allowed N L a,
          f z ∂((Paths.torusLebesgue N L).prod (Paths.torusLebesgue N L)) :=
      (setLIntegral_eq_of_support_subset hs).symm
    _ = ∫⁻ X in Paths.allowed N L a, ∫⁻ Y in Paths.allowed N L a,
        Winding.halfKernel N L a β X Y ^ 2
        ∂Paths.torusLebesgue N L ∂Paths.torusLebesgue N L := by
      rw [← Measure.prod_restrict]
      exact lintegral_prod _ ((halfKernel_measurable N L a β).pow_const 2).aemeasurable
    _ = Paths.partition N L a β := hfactor.2

theorem HalfKernelL2Statement_holds : SFLean.Full.Response.HalfKernelL2Statement := by
  intro hlaw hwind hfactor N hN L a β ha hne
  have hstd : Winding.Std N L a := ⟨hN, ha, hne⟩
  have hfinite := (hwind N L a β hstd).1.2.1
  have hint := halfKernel_square_integral N L a β (hfactor N L a β hstd)
  rw [← hlaw N L] at hint
  have hk := halfKernel_measurable N L a β
  have hsq := ae_lt_top (hk.pow_const 2) (hint.trans_ne hfinite)
  constructor
  · filter_upwards [hsq] with z hz
    intro ht
    simp [ht] at hz
  · apply MemLp.ofReal
    apply (memLp_two_iff_integrable_sq hk.ennreal_toReal.aestronglyMeasurable).2
    have hi := integrable_toReal_of_lintegral_ne_top (hk.pow_const 2).aemeasurable
      (hint.trans_ne hfinite)
    simpa only [ENNReal.toReal_pow] using hi

end SFLean.Full.W.WRX024
