module

public import SFLean.W.DEDUP10.FiberBound
public import SFLean.W.ARM22.Synthesis
public import SFLean.W.THW008.Coordinates

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

namespace SFLean.Full.W.DEDUP10
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.ARM22 (phase consEquiv consEquiv_apply integral_norm_sq)

theorem cons_preserving (g : Geometry) (n : ℕ) :
    MeasurePreserving (consEquiv n)
      ((configLaw g n).prod (pointLaw g)) (configLaw g (n+1)) := by
  let := THW008.pointLaw_sigmaFinite g
  let := THW008.configLaw_sigmaFinite g n
  exact ((measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => pointLaw g) 0).symm).comp
      Measure.measurePreserving_swap

theorem cons_integrable_norm_sq (g : Geometry) (n : ℕ) (u : Scalar g (n+1)) :
    Integrable (fun z : Config n × Point => ‖u (Fin.cons z.2 z.1)‖^2)
      ((configLaw g n).prod (pointLaw g)) := by
  have hm := (Lp.memLp u).comp_measurePreserving (cons_preserving g n)
  simpa only [Function.comp_def, consEquiv_apply] using
    hm.integrable_norm_pow (by decide : 2 ≠ 0)

theorem integral_cons_norm_sq (g : Geometry) (n : ℕ) (u : Scalar g (n+1)) :
    (∫ X, ∫ y, ‖u (Fin.cons y X)‖^2 ∂pointLaw g ∂configLaw g n) = ‖u‖^2 := by
  let := THW008.pointLaw_sigmaFinite g
  let := THW008.configLaw_sigmaFinite g n
  calc
    _ = ∫ z : Config n × Point, ‖u (Fin.cons z.2 z.1)‖^2
        ∂((configLaw g n).prod (pointLaw g)) :=
      (integral_prod _ (cons_integrable_norm_sq g n u)).symm
    _ = ∫ Y, ‖u Y‖^2 ∂configLaw g (n+1) := by
      simpa only [consEquiv_apply] using
        (cons_preserving g n).integral_comp' (fun Y => ‖u Y‖^2)
    _ = _ := integral_norm_sq _ u

theorem insertion_synthesis_norm_sq (g : Geometry) (hV : 0 < size g) (r : ℝ)
    (w : Orbital) (hw : orbitalValid g w) (hb : w.bound ≤ 2/size g)
    (n : ℕ) (l : ℝ) (hbox : SFLean.Full.Contrib.DEDUP.FourierBox g l)
    (f : FrameData g (n+1))
    (hlat : SFLean.Full.Contrib.DEDUP.LatticeAt l f.frequencies)
    (hins : ∀ k ∈ f.frequencies, ∀ v : Scalar g n,
      ∀ᵐ Y ∂configLaw g (n+1),
        f.insertion k v Y = v (Fin.tail Y) *
          (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ) * phase k (Y 0))
    (v : Point → Scalar g n) :
    ‖∑ k ∈ f.frequencies, f.insertion k (v k)‖^2 ≤
      (8*l^3/size g) * ∑ k ∈ f.frequencies, ‖v k‖^2 := by
  classical
  let := THW008.pointLaw_sigmaFinite g
  let := THW008.configLaw_sigmaFinite g n
  let u : Scalar g (n+1) := ∑ k ∈ f.frequencies, f.insertion k (v k)
  let a (X : Config n) (y : Point) := normalizedOrbital g r w X y
  let C : ℝ := 8*l^3/size g
  have hu : ∀ᵐ Y ∂configLaw g (n+1),
      u Y = (a (Fin.tail Y) (Y 0) : ℂ) *
        ∑ k ∈ f.frequencies, v k (Fin.tail Y) * phase k (Y 0) := by
    have hterms : ∀ᵐ Y ∂configLaw g (n+1), ∀ k ∈ f.frequencies,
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
  have hprod : ∀ᵐ z ∂(configLaw g n).prod (pointLaw g),
      u (Fin.cons z.2 z.1) = (a z.1 z.2 : ℂ) *
        ∑ k ∈ f.frequencies, v k z.1 * phase k z.2 := by
    simpa only [consEquiv_apply, Fin.tail_cons, Fin.cons_zero] using
      (cons_preserving g n).quasiMeasurePreserving.ae hu
  have hi := cons_integrable_norm_sq g n u
  have hright : Integrable
      (fun X => C * ∑ k ∈ f.frequencies, ‖v k X‖^2) (configLaw g n) := by
    exact (integrable_finsetSum f.frequencies
      (fun k _ => (Lp.memLp (v k)).integrable_norm_pow (by decide : 2 ≠ 0))).const_mul C
  calc
    ‖u‖^2 = ∫ X, ∫ y, ‖u (Fin.cons y X)‖^2 ∂pointLaw g ∂configLaw g n :=
      (integral_cons_norm_sq g n u).symm
    _ ≤ ∫ X, C * ∑ k ∈ f.frequencies, ‖v k X‖^2 ∂configLaw g n := by
      apply integral_mono_ae hi.integral_prod_left hright
      filter_upwards [hi.prod_right_ae, Measure.ae_ae_of_ae_prod hprod] with X hX heq
      have heqnorm : (fun y => ‖u (Fin.cons y X)‖^2) =ᵐ[pointLaw g]
          (fun y => ‖(a X y : ℂ) * ∑ k ∈ f.frequencies, v k X * phase k y‖^2) := by
        filter_upwards [heq] with y hy
        rw [hy]
      calc
        _ = ∫ y, ‖(a X y : ℂ) * ∑ k ∈ f.frequencies, v k X * phase k y‖^2
            ∂pointLaw g := integral_congr_ae heqnorm
        _ ≤ _ := orbital_synthesis_bound g r w hw hb hV l hbox f.frequencies hlat
          (fun k => v k X) X (hX.congr heqnorm)
    _ = C * ∑ k ∈ f.frequencies, ‖v k‖^2 := by
      rw [integral_const_mul, integral_finsetSum]
      · simp only [integral_norm_sq]
      · intro k hk
        exact (Lp.memLp (v k)).integrable_norm_pow (by decide : 2 ≠ 0)

end SFLean.Full.W.DEDUP10
