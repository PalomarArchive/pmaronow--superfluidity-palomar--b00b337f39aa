module

public import SFLean.Full.Contrib.ACAL28.TensorDomain

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID207
open Thermal.Energy THW079

def tensorConfigLeft (g : Geometry) (n k : ℕ) (f : Scalar g n) :
    Scalar g k →L[ℂ] Scalar g (n+k) := by
  letI := configLaw_sigmaFinite g n
  letI := configLaw_sigmaFinite g k
  exact LinearMap.mkContinuous
    { toFun := fun h => tensorConfig g n k h f
      map_add' := by
        intro h h'
        apply Lp.ext
        have heq : ∀ᵐ Y ∂configLaw g k, (h+h') Y = h Y + h' Y :=
          Lp.coeFn_add h h'
        have hadd := (splitConfig_preserving g n k).quasiMeasurePreserving.tendsto_ae.eventually
          (show ∀ᵐ z : Config n × Config k ∂(configLaw g n).prod (configLaw g k),
            (h + h') z.2 = h z.2 + h' z.2 from
            quasiMeasurePreserving_snd.tendsto_ae.eventually heq)
        filter_upwards [coe_tensorConfig g n k (h+h') f,
          coe_tensorConfig g n k h f, coe_tensorConfig g n k h' f,
          Lp.coeFn_add (tensorConfig g n k h f) (tensorConfig g n k h' f), hadd]
          with X ha hb hc hd he
        change (tensorConfig g n k (h+h') f) X =
          (tensorConfig g n k h f + tensorConfig g n k h' f) X
        change (h+h') (fun i => X (Fin.natAdd n i)) =
          h (fun i => X (Fin.natAdd n i)) + h' (fun i => X (Fin.natAdd n i)) at he
        simp only [Pi.add_apply] at hd
        rw [ha, hd, hb, hc, he, mul_add]
      map_smul' := by
        intro c h
        apply Lp.ext
        have heq : ∀ᵐ Y ∂configLaw g k, (c • h) Y = c * h Y := Lp.coeFn_smul c h
        have hsmul := (splitConfig_preserving g n k).quasiMeasurePreserving.tendsto_ae.eventually
          (show ∀ᵐ z : Config n × Config k ∂(configLaw g n).prod (configLaw g k),
            (c • h) z.2 = c • h z.2 from
            quasiMeasurePreserving_snd.tendsto_ae.eventually heq)
        filter_upwards [coe_tensorConfig g n k (c • h) f,
          coe_tensorConfig g n k h f,
          Lp.coeFn_smul c (tensorConfig g n k h f), hsmul] with X ha hb hc hd
        simp only [Pi.smul_apply, smul_eq_mul] at hc hd
        change (tensorConfig g n k (c • h) f) X = (c • tensorConfig g n k h f) X
        change (c • h) (fun i => X (Fin.natAdd n i)) =
          c * h (fun i => X (Fin.natAdd n i)) at hd
        rw [ha, hc, hb, hd]
        ring }
    ‖f‖ (fun h => by
      change ‖tensorConfig g n k h f‖ ≤ ‖f‖ * ‖h‖
      exact (norm_tensorConfig g n k h f).le)

theorem tensorJet_continuous_left (g : Geometry) (n k : ℕ) (v : Jet g k) :
    Continuous (fun u : Jet g n => tensorJet g n k u v) := by
  apply Continuous.prodMk
  · exact (tensorConfig g n k v.1).continuous.comp continuous_fst
  · apply continuous_pi
    rintro ⟨i,c⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      exact (tensorConfig g n k v.1).continuous.comp
        ((continuous_apply (i,c)).comp continuous_snd)
    | right i =>
      simp only [Fin.addCases_right]
      exact (tensorConfig g n k (v.2 (i,c))).continuous.comp continuous_fst

theorem tensorJet_continuous_right (g : Geometry) (n k : ℕ) (u : Jet g n) :
    Continuous (fun v : Jet g k => tensorJet g n k u v) := by
  apply Continuous.prodMk
  · exact (tensorConfigLeft g n k u.1).continuous.comp continuous_fst
  · apply continuous_pi
    rintro ⟨i,c⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      exact (tensorConfigLeft g n k (u.2 (i,c))).continuous.comp continuous_fst
    | right i =>
      simp only [Fin.addCases_right]
      exact (tensorConfigLeft g n k u.1).continuous.comp
        ((continuous_apply (i,c)).comp continuous_snd)

end SFLean.Full.W.RESID207
