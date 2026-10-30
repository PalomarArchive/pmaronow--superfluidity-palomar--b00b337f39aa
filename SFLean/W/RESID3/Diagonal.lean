module

public import SFLean.Full.Contrib.RESID213.Diagonal
public import SFLean.W.RESID214.CompanionPair
public import SFLean.W.RESID210.SandwichIntegral

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID3
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem CompanionDiagonalStatement_holds :
    SFLean.Full.Contrib.RESID213.CompanionDiagonalStatement := by
  intro p d hp hd hhalf G hG τ hτ hc hM k
  have hγ := (hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) SFLean.Full.W.ACAL43.zero_boundedField).2.1
  have hsγ : spectralStateValid (gibbs p d p.N (fun _ => 0)) :=
    ⟨hγ.1, hγ.2.1, fun l hl => (hγ.2.2.1 l hl).2, hγ.2.2.2⟩
  have hsτ : spectralStateValid τ :=
    ⟨hτ.1, hτ.2.1, fun l hl => (hτ.2.2.1 l hl).2, hτ.2.2.2⟩
  obtain ⟨A, B, hB, hBB, hA, hK⟩ := hhalf
  have hAop : A = SFLean.Full.W.THX002.stateOperator
      (gibbs p d p.N (fun _ => 0)) := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [hA, SFLean.Full.W.THX002.stateOperator_pair hsγ]
  have hBBop : B.comp B = SFLean.Full.W.THX002.stateOperator
      (gibbs p d p.N (fun _ => 0)) := hBB.trans hAop
  let u := (d.eigenjet p.N (fun _ => 0) k).1
  have he := SFLean.Full.W.RESID214.gibbs_root_eigenvector p d hp hd
    A B hB hBB hA k
  have hpair := SFLean.Full.W.RESID210.CompanionPairingStatement_holds
    p d hsγ B hB hBBop hK G hG hM τ hsτ hc u u
  have hw : 0 ≤ (gibbs p d p.N (fun _ => 0)).weight k := hγ.1 k
  have hnorm : ‖SFLean.Full.W.THW076.expOnScalar hG (B u)‖ ^ 2 =
      (gibbs p d p.N (fun _ => 0)).weight k *
        ‖SFLean.Full.W.THW076.expOnScalar hG u‖ ^ 2 := by
    rw [he, map_smul, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hw]
  have hr := congrArg Complex.re hpair
  simp only [← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul] at hr
  have hins : (inner ℂ (SFLean.Full.W.THW076.expOnScalar hG (B u))
      (SFLean.Full.W.THW076.expOnScalar hG (B u))).re =
      ‖SFLean.Full.W.THW076.expOnScalar hG (B u)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hins] at hr
  change (statePair τ u u).re = (tiltMoment p d G)⁻¹ *
    ‖SFLean.Full.W.THW076.expOnScalar hG (B u)‖ ^ 2 at hr
  rw [hnorm] at hr
  change tiltMoment p d G * (statePair τ u u).re =
    (gibbs p d p.N (fun _ => 0)).weight k * ‖SFLean.Full.W.THW076.expOnScalar hG u‖ ^ 2
  rw [hr]
  rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]

end SFLean.Full.W.RESID3
