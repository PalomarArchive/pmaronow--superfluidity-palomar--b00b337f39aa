module

public import SFLean.W.RESID202.Scaling
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID202
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID202

theorem modeDensity_integral (g : Geometry) (e : ℕ → ℝ) (u : ℕ → Jet g 1)
    (hu : Orthonormal ℂ (fun k => (u k).1)) (s : SFLean.Full.Defs.Paths.Duration) :
    (∫⁻ X, modeDensity g e u s X ∂configLaw g 1) =
      ∑' k, heatWeight s.val⁻¹ (e k : EReal) := by
  unfold modeDensity
  rw [lintegral_tsum]
  · apply tsum_congr
    intro k
    have hfinite : heatWeight s.val⁻¹ (e k : EReal) ≠ ⊤ := by
      simp [heatWeight]
    rw [lintegral_const_mul' _ _ hfinite,
      SFLean.Full.Contrib.CC01.HalfTrace.integral_sq_norm _ (Lp.memLp (u k).1),
      Lp.toLp_coeFn, hu.norm_eq_one k]
    simp
  · intro k
    exact aemeasurable_const.mul
      (((Lp.aestronglyMeasurable (u k).1).norm.pow 2).aemeasurable.ennreal_ofReal)

theorem modes_scaled_heat_integral (g : Geometry) (O : Set Point)
    (e : ℕ → ℝ) (u : ℕ → Jet g 1) (hu : OneParticleModes g O e u)
    (a : ℝ) (ha : 0 < a) (t : SFLean.Full.Defs.Paths.Duration) :
    (∑' k, heatWeight t.val⁻¹
      (minmaxOn (formDomain g 0 1 O true) (fun v => a * kinetic v) k)) =
      ∫⁻ X, modeDensity g e u ⟨a * t.val, mul_pos ha t.property⟩ X ∂configLaw g 1 := by
  rw [modeDensity_integral g e u hu.1]
  apply tsum_congr
  intro k
  rw [minmaxOn_positive_scale _ _ a ha, hu.2.1 k]
  exact heatWeight_scaled_level a t.val (e k)

theorem oneParticle_lintegral (g : Geometry) (f : Point → ℝ≥0∞) :
    (∫⁻ X : Config 1, f (X 0) ∂configLaw g 1) = ∫⁻ x, f x ∂pointLaw g := by
  exact (measurePreserving_piUnique (fun _ : Fin 1 => pointLaw g)).lintegral_comp_emb
    (MeasurableEquiv.piUnique (fun _ : Fin 1 => Point)).measurableEmbedding f

theorem mode_heat_le_bridgeTrace
    (hdiag : OneParticleModeDiagonalStatement)
    (g : Geometry) (hg : geometryValid g) (O : Set Point) (hO : IsOpen O)
    (hfinite : pointLaw g (physicalRegion g ∩ O) ≠ ⊤)
    (e : ℕ → ℝ) (u : ℕ → Jet g 1) (hu : OneParticleModes g O e u)
    (a : ℝ) (ha : 0 < a) (t : SFLean.Full.Defs.Paths.Duration) :
    (∑' k, heatWeight t.val⁻¹
      (minmaxOn (formDomain g 0 1 O true) (fun v => a * kinetic v) k)) ≤
      SFLean.Full.Contrib.ACAL17.killedDiagonalTrace g O
        ⟨a * t.val, mul_pos ha t.property⟩ := by
  rw [modes_scaled_heat_integral g O e u hu a ha t]
  refine (lintegral_mono_ae (hdiag g hg O hO hfinite e u hu _)).trans_eq ?_
  rw [oneParticle_lintegral]
  apply lintegral_indicator
  apply MeasurableSet.inter ?_ hO.measurableSet
  cases g with
  | torus L => exact MeasurableSet.univ
  | container U => exact hg.1.1.measurableSet

end SFLean.Full.W.RESID202
