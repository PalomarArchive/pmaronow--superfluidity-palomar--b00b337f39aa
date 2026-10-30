module

public import SFLean.Full.Contrib.RESID330.SpectralNodes
public import SFLean.W.RESID220.Spectral
public import SFLean.W.ARM04.Minmax
public import SFLean.W.OPW035.GaussianLatticeHeat

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID330
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID220
open SFLean.Full.Contrib.RESID330

theorem labelled_torus_free_level (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ)
    (W : Point → ℝ) (M : ℝ) (hW : boundedField W) (hM : ∀ x, W x ≤ M)
    (e : ℕ ≃ (Direction j → ℤ))
    (he : Monotone (fun k => SFLean.Full.Operators.freeTorusEnergy j L (e k))) (k : ℕ) :
    ((SFLean.Full.Operators.freeTorusEnergy j L (e k) - (j : ℝ) * M : ℝ) : EReal) ≤
      minmaxOn (formDomain (.torus L) r j univ false) (fieldEnergy W) k := by
  let s : Jet (.torus L) j →ₗ[ℂ] Scalar (.torus L) j := LinearMap.fst ℂ _ _
  let F : Jet (.torus L) j →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi fun i =>
    (innerSL ℂ (NIX014.fourierBasis j L (e i.val))).toLinearMap.comp
      ((THW003.scalarTransport j L).toLinearMap.comp s)
  apply SFLean.Full.Operators.Fix.Reuse.OPW043.minmax_ge_of_finite_coordinates
    s (formDomain (.torus L) r j univ false) (fieldEnergy W) k
    (SFLean.Full.Operators.freeTorusEnergy j L (e k) - (j : ℝ) * M) F
    (THX001.form_scalar_injOn (.torus L) r j univ false)
  intro u hu hz
  have hmem : THW003.jetTransport j L u ∈ OAI.HardSphere.dirichletDomain j L r := by
    rw [← THW003.jetTransport_formDomain]
    exact ⟨u, hu, rfl⟩
  have hz' : ∀ i : Fin k, inner ℂ (NIX014.fourierBasis j L (e i.val))
      (THW003.jetTransport j L u).1 = 0 := fun i => congrFun hz i
  have ht := NIX014.fourier_tail_lower hmem e he k hz'
  have ht' : SFLean.Full.Operators.freeTorusEnergy j L (e k) * ‖u.1‖ ^ 2 ≤ kinetic u := by
    change SFLean.Full.Operators.freeTorusEnergy j L (e k) *
      ‖(THW003.jetTransport j L u).1‖ ^ 2 ≤
      OAI.HardSphere.energy (THW003.jetTransport j L u) at ht
    rw [THW003.jetTransport_scalar, THW003.jetTransport_energy,
      LinearIsometryEquiv.norm_map] at ht
    exact ht
  have hp := THX001.potential_le hW hM u
  change (SFLean.Full.Operators.freeTorusEnergy j L (e k) - (j : ℝ) * M) * ‖u.1‖ ^ 2 ≤
    kinetic u - potential W u
  nlinarith

theorem torus_labelled_heat_summable (L : OAI.HardSphere.Length) (r : ℝ)
    (j : ℕ) (hj : 0 < j) (W : Point → ℝ) (hW : boundedField W)
    (a : ℕ → ℝ) (v : ℕ → Jet (.torus L) j)
    (hf : LabelledEigenfamily (.torus L) r j W a v) (t : ℝ) (ht : 0 < t) :
    Summable (fun k => Real.exp (-t * a k)) := by
  obtain ⟨M, _, hM⟩ := hW.2
  obtain ⟨e, he⟩ := OPW033.FreeTorusEnumerationStatement_holds j hj L
  have hl (k : ℕ) : SFLean.Full.Operators.freeTorusEnergy j L (e k) - (j : ℝ) * M ≤ a k := by
    apply EReal.coe_le_coe_iff.mp
    exact (labelled_torus_free_level j L r W M hW (fun x => (hM x).2) e he k).trans_eq
      (RESID220.labelled_minmax hW hf.2.2.1 hf.2.2.2.1 hf.1 hf.2.2.2.2 k)
  have hfree : Summable (fun k =>
      Real.exp (-t * SFLean.Full.Operators.freeTorusEnergy j L (e k))) := by
    have hne := OPW035.freeTorusHeat_ne_top j L ht
    have hsum : Summable (fun m : Direction j → ℤ =>
        Real.exp (-t * SFLean.Full.Operators.freeTorusEnergy j L m)) := by
      have hh := (ENNReal.hasSum_toReal hne).summable
      simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hh
    exact hsum.comp_injective e.injective
  apply Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _)
    (f := fun k => Real.exp (t * (j : ℝ) * M) *
      Real.exp (-t * SFLean.Full.Operators.freeTorusEnergy j L (e k)))
  · intro k
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (hl k) ht.le]
  · exact hfree.mul_left _

theorem LabelledHeatTraceSummabilityStatement_of_container
    (hc : ContainerLabelledHeatTraceSummabilityStatement) :
    LabelledHeatTraceSummabilityStatement := by
  intro g hg r j W hr hj hW a v hf t ht
  cases g with
  | torus L => exact torus_labelled_heat_summable L r j hj W hW a v hf t ht
  | container U => exact hc U hg r j W hr hj hW a v hf t ht

end SFLean.Full.W.RESID330
