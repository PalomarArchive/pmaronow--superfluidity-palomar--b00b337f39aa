module

public import SFLean.W.ARM22.Fourier
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

namespace SFLean.Full.W.ARM22
open SFLean.Full.Thermal.Energy

def consEquiv (n : ℕ) : Config n × Point ≃ᵐ Config (n+1) :=
  (MeasurableEquiv.prodComm : Config n × Point ≃ᵐ Point × Config n).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Point) 0).symm

theorem consEquiv_apply (n : ℕ) (z : Config n × Point) :
    consEquiv n z = Fin.cons z.2 z.1 := by
  simp [consEquiv, MeasurableEquiv.prodComm,
    MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

theorem cons_preserving (L : OAI.HardSphere.Length) (n : ℕ) :
    MeasurePreserving (consEquiv n)
      ((configLaw (.torus L) n).prod (pointLaw (.torus L)))
      (configLaw (.torus L) (n+1)) := by
  have := pointLaw_finite L
  have := configLaw_finite L n
  exact ((measurePreserving_piFinSuccAbove
      (fun _ : Fin (n+1) => pointLaw (.torus L)) 0).symm).comp
    Measure.measurePreserving_swap

theorem cons_integrable_norm_sq (L : OAI.HardSphere.Length) (n : ℕ)
    (u : Scalar (.torus L) (n+1)) :
    Integrable (fun z : Config n × Point => ‖u (Fin.cons z.2 z.1)‖^2)
      ((configLaw (.torus L) n).prod (pointLaw (.torus L))) := by
  have hm := (Lp.memLp u).comp_measurePreserving (cons_preserving L n)
  simpa only [Function.comp_def, consEquiv_apply] using
    hm.integrable_norm_pow (by decide : 2 ≠ 0)

theorem integral_cons_norm_sq (L : OAI.HardSphere.Length) (n : ℕ)
    (u : Scalar (.torus L) (n+1)) :
    (∫ X, ∫ y, ‖u (Fin.cons y X)‖^2 ∂pointLaw (.torus L)
      ∂configLaw (.torus L) n) = ‖u‖^2 := by
  have := pointLaw_finite L
  have := configLaw_finite L n
  calc
    _ = ∫ z : Config n × Point, ‖u (Fin.cons z.2 z.1)‖^2
        ∂((configLaw (.torus L) n).prod (pointLaw (.torus L))) :=
      (integral_prod _ (cons_integrable_norm_sq L n u)).symm
    _ = ∫ Y, ‖u Y‖^2 ∂configLaw (.torus L) (n+1) := by
      simpa only [consEquiv_apply] using
        (cons_preserving L n).integral_comp' (fun Y => ‖u Y‖^2)
    _ = _ := integral_norm_sq _ u

theorem insertion_synthesis_norm_sq (L : OAI.HardSphere.Length) (r : ℝ) (n : ℕ)
    (f : FrameData (.torus L) (n+1))
    (hlat : ∀ k ∈ f.frequencies,
      ∃ m : Fin 3 → ℤ, ∀ c, k c = 2*Real.pi*(m c : ℝ)/L.val)
    (hins : ∀ k ∈ f.frequencies, ∀ v : Scalar (.torus L) n,
      ∀ᵐ Y ∂configLaw (.torus L) (n+1),
        f.insertion k v Y = v (Fin.tail Y) *
          (normalizedOrbital (.torus L) r (SFLean.Full.W.THW051.torusOrbital L)
            (Fin.tail Y) (Y 0) : ℂ) * phase k (Y 0))
    (v : Point → Scalar (.torus L) n) :
    ‖∑ k ∈ f.frequencies, f.insertion k (v k)‖^2 ≤
      4 * ∑ k ∈ f.frequencies, ‖v k‖^2 := by
  classical
  have := pointLaw_finite L
  have := configLaw_finite L n
  let u : Scalar (.torus L) (n+1) := ∑ k ∈ f.frequencies, f.insertion k (v k)
  let a (X : Config n) (y : Point) :=
    normalizedOrbital (.torus L) r (SFLean.Full.W.THW051.torusOrbital L) X y
  have ha (X : Config n) (y : Point) : a X y ^ 2 ≤ 4*(L.val^3)⁻¹ := by
    simpa only [a, SFLean.Full.W.THW051.torusOrbital_square, size] using
      SFLean.Full.W.THW036.normalizedOrbital_sq_le (.torus L) r
        (SFLean.Full.W.THW051.torusOrbital L) X y
  have hu : ∀ᵐ Y ∂configLaw (.torus L) (n+1),
      u Y = (a (Fin.tail Y) (Y 0) : ℂ) *
        ∑ k ∈ f.frequencies, v k (Fin.tail Y) * phase k (Y 0) := by
    have hterms : ∀ᵐ Y ∂configLaw (.torus L) (n+1), ∀ k ∈ f.frequencies,
        f.insertion k (v k) Y = v k (Fin.tail Y) *
          (a (Fin.tail Y) (Y 0) : ℂ) * phase k (Y 0) := by
      apply (Filter.eventually_all_finset f.frequencies).mpr
      intro k hk
      exact hins k hk (v k)
    filter_upwards [Lp.coeFn_finsetSum f.frequencies (fun k => f.insertion k (v k)),
      hterms] with Y hsum hterms
    change (∑ k ∈ f.frequencies, f.insertion k (v k)) Y = _
    rw [hsum]
    simp only [Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hterms k hk]
    ring
  have hprod : ∀ᵐ z ∂(configLaw (.torus L) n).prod (pointLaw (.torus L)),
      u (Fin.cons z.2 z.1) = (a z.1 z.2 : ℂ) *
        ∑ k ∈ f.frequencies, v k z.1 * phase k z.2 := by
    simpa only [consEquiv_apply, Fin.tail_cons, Fin.cons_zero] using
      (cons_preserving L n).quasiMeasurePreserving.ae hu
  have hi := cons_integrable_norm_sq L n u
  have hright : Integrable
      (fun X => 4 * ∑ k ∈ f.frequencies, ‖v k X‖^2) (configLaw (.torus L) n) := by
    exact (integrable_finsetSum f.frequencies
      (fun k _ => (Lp.memLp (v k)).integrable_norm_pow (by decide : 2 ≠ 0))).const_mul 4
  calc
    ‖u‖^2 = ∫ X, ∫ y, ‖u (Fin.cons y X)‖^2 ∂pointLaw (.torus L)
        ∂configLaw (.torus L) n := (integral_cons_norm_sq L n u).symm
    _ ≤ ∫ X, 4 * ∑ k ∈ f.frequencies, ‖v k X‖^2 ∂configLaw (.torus L) n := by
      apply integral_mono_ae hi.integral_prod_left hright
      filter_upwards [hi.prod_right_ae, Measure.ae_ae_of_ae_prod hprod] with X hX heq
      let S (y : Point) := ∑ k ∈ f.frequencies, v k X * phase k y
      have hS : MemLp S 2 (pointLaw (.torus L)) := by
        exact memLp_finsetSum f.frequencies
          (fun k _ => (phase_memLp L k).const_mul (v k X))
      calc
        _ ≤ ∫ y, (4*(L.val^3)⁻¹) * ‖S y‖^2 ∂pointLaw (.torus L) := by
          apply integral_mono_ae hX
            ((hS.integrable_norm_pow (by decide : 2 ≠ 0)).const_mul (4*(L.val^3)⁻¹))
          filter_upwards [heq] with y hy
          rw [hy, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          exact mul_le_mul_of_nonneg_right (ha X y) (sq_nonneg _)
        _ = 4 * ∑ k ∈ f.frequencies, ‖v k X‖^2 := by
          rw [integral_const_mul, phase_synthesis_integral L f.frequencies hlat]
          have hV : L.val^3 ≠ 0 := ne_of_gt (pow_pos L.property 3)
          field_simp [L.property.ne']
    _ = 4 * ∑ k ∈ f.frequencies, ‖v k‖^2 := by
      rw [integral_const_mul, integral_finsetSum]
      · simp only [integral_norm_sq]
      · intro k hk
        exact (Lp.memLp (v k)).integrable_norm_pow (by decide : 2 ≠ 0)

end SFLean.Full.W.ARM22
