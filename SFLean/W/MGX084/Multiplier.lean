module

public import SFLean.W.MGX084.PathLaw

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX084
open SFLean.Full.Magnetic
open SFLean.Full.Defs

theorem valid_withPotential (p : Problem) (hp : Valid p)
    (V : State p → ℝ) (hc : Continuous V) (hb : ∀ X, |V X| ≤ p.bound) :
    Valid (withPotential p V) := by
  rcases hp with ⟨hN, hO, hC, _, hB, _, hR, hpos⟩
  exact ⟨hN, hO, hC, hc.measurable, hB, hb, hR, hpos⟩

theorem potentialIntegral_bound (p : Problem) (hp : Valid p) (t : ℝ) (ht : 0 ≤ t)
    (x : Path p) : |potentialIntegral p t x| ≤ p.bound * t := by
  have := timeLaw_probability
  have hb : ‖∫ s, p.potential (x s) ∂timeLaw‖ ≤ p.bound := by
    simpa using norm_integral_le_of_norm_le_const (μ := timeLaw)
      (f := fun s => p.potential (x s)) (C := p.bound)
      (Eventually.of_forall fun s => by
        simpa only [Real.norm_eq_abs] using hp.2.2.2.2.2.1 (x s))
  simpa only [potentialIntegral, abs_mul, abs_of_nonneg ht, mul_comm t,
    Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hb ht

theorem multiplier_aestronglyMeasurable (h8 : N8ConstructionStatement)
    (p : Problem) (hp : Valid p) (t : ℝ) (ht : 0 ≤ t) :
    AEStronglyMeasurable (multiplier p t) (freeLaw p t) := by
  have := torusLaw_finite p.N p.M
  let one : Hilbert p := (memLp_const (1 : ℂ)).toLp (fun _ => (1 : ℂ))
  have hone : (one : State p → ℂ) =ᵐ[SFLean.Full.Operators.torusLaw p.N p.M]
      (fun _ => (1 : ℂ)) := MemLp.coeFn_toLp _
  have h0 := (endpoint_preserving p t Paths.zeroTime).quasiMeasurePreserving.ae_eq_comp hone
  have h1 := (endpoint_preserving p t Paths.oneTime).quasiMeasurePreserving.ae_eq_comp hone
  apply ((h8 p hp t ht).1 one one).1.aestronglyMeasurable.congr
  filter_upwards [h0, h1] with x hx0 hx1
  change one (x Paths.zeroTime) = 1 at hx0
  change one (x Paths.oneTime) = 1 at hx1
  simp [pathPairing, hx0, hx1]

theorem multiplier_bound (p : Problem) (hp : Valid p) (t : ℝ) (ht : 0 ≤ t)
    (x : Path p) : ‖multiplier p t x‖ ≤ Real.exp (p.bound * t) := by
  classical
  by_cases hx : x ∈ survival p
  · simp only [multiplier, indicator_of_mem hx, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa using (neg_le_abs (potentialIntegral p t x)).trans
      (potentialIntegral_bound p hp t ht x)
  · simp [multiplier, hx, Real.exp_nonneg]

theorem multiplier_tendsto (p : Problem) (V : ℕ → State p → ℝ) (t : ℝ)
    (x : Path p)
    (h : Tendsto (fun n => potentialIntegral (withPotential p (V n)) t x)
      atTop (𝓝 (potentialIntegral p t x))) :
    Tendsto (fun n => multiplier (withPotential p (V n)) t x) atTop
      (𝓝 (multiplier p t x)) := by
  classical
  dsimp only [withPotential] at *
  by_cases hx : x ∈ survival p
  · have hlim : Tendsto (fun n => Complex.exp
        (-Complex.I * (inner ℝ p.field (pathArea p x) : ℂ) -
          (potentialIntegral (withPotential p (V n)) t x : ℂ))) atTop
        (𝓝 (Complex.exp (-Complex.I * (inner ℝ p.field (pathArea p x) : ℂ) -
          (potentialIntegral p t x : ℂ)))) :=
      (tendsto_const_nhds.sub
        (Complex.continuous_ofReal.continuousAt.tendsto.comp h)).cexp
    convert hlim using 1
    · funext n
      change (survival p).indicator _ x = _
      rw [indicator_of_mem hx]
      rfl
    · simp only [multiplier, indicator_of_mem hx]
  · convert (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)) using 1
    · funext n
      change (survival p).indicator _ x = 0
      exact indicator_of_notMem hx _
    · simp only [multiplier, indicator_of_notMem hx]

theorem weightedPath_memLp (h8 : N8ConstructionStatement)
    (p : Problem) (hp : Valid p) (t : ℝ) (ht : 0 ≤ t) (f : Hilbert p) :
    MemLp (fun x : Path p => multiplier p t x * f (x Paths.oneTime)) 2
      (freeLaw p t) := by
  exact (memLp_top_of_bound (multiplier_aestronglyMeasurable h8 p hp t ht)
    (Real.exp (p.bound * t))
    (Eventually.of_forall (multiplier_bound p hp t ht))).mul
      ((Lp.memLp f).comp_measurePreserving (endpoint_preserving p t Paths.oneTime))

def weightedPath (h8 : N8ConstructionStatement)
    (p : Problem) (hp : Valid p) (t : ℝ) (ht : 0 ≤ t) (f : Hilbert p) :
    Lp ℂ 2 (freeLaw p t) :=
  (weightedPath_memLp h8 p hp t ht f).toLp
    (fun x => multiplier p t x * f (x Paths.oneTime))

theorem weightedPath_ae (h8 : N8ConstructionStatement)
    (p : Problem) (hp : Valid p) (t : ℝ) (ht : 0 ≤ t) (f : Hilbert p) :
    (weightedPath h8 p hp t ht f : Path p → ℂ) =ᵐ[freeLaw p t]
      (fun x => multiplier p t x * f (x Paths.oneTime)) :=
  MemLp.coeFn_toLp _

def endpointPull (p : Problem) (t : ℝ) (s : Paths.Time) :
    Hilbert p →L[ℂ] Lp ℂ 2 (freeLaw p t) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : Path p => x s)
    (endpoint_preserving p t s)).toContinuousLinearMap

theorem endpointPull_ae (p : Problem) (t : ℝ) (s : Paths.Time) (f : Hilbert p) :
    (endpointPull p t s f : Path p → ℂ) =ᵐ[freeLaw p t] (fun x => f (x s)) :=
  Lp.coeFn_compMeasurePreserving f (endpoint_preserving p t s)

theorem transition_factor (h8 : N8ConstructionStatement)
    (p : Problem) (hp : Valid p) (t : ℝ) (ht : 0 ≤ t) (f : Hilbert p) :
    transition p t f =
      (endpointPull p t Paths.zeroTime).adjoint (weightedPath h8 p hp t ht f) := by
  apply ext_inner_left ℂ
  intro g
  rw [((h8 p hp t ht).1 g f).2, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [endpointPull_ae p t Paths.zeroTime g,
    weightedPath_ae h8 p hp t ht f] with x hxg hxf
  rw [hxg, hxf]
  simp only [pathPairing, RCLike.inner_apply, starRingEnd_apply]
  ring

end SFLean.Full.W.MGX084
