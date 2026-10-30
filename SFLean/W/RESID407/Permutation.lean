module

public import SFLean.Full.Contrib.RESID407.Tensor
public import SFLean.W.RESID323.Tensor

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators

namespace SFLean.Full.W.RESID407
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID323
open SFLean.Full.Contrib.RESID407 SFLean.Full.W.THW079

 theorem productScalar_ae (g : Geometry) (e : ℕ → Scalar g 1) (n : ℕ)
    (m : Fin (n+1) → ℕ) :
    productScalar e n m =ᵐ[configLaw g (n+1)]
      (fun X => ∏ i, e (m i) (fun _ => X i)) := by
  induction n with
  | zero =>
    filter_upwards with X
    change e (m 0) X = _
    rw [Fin.prod_univ_one]
    congr 1
    funext i
    congr 1
    apply Fin.ext
    omega
  | succ n ih =>
    let _ := configLaw_sigmaFinite g (n+1)
    let _ := configLaw_sigmaFinite g 1
    have h := (splitConfig_preserving g (n+1) 1).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae (ih (Fin.init m)))
    filter_upwards [coe_tensorConfig g (n+1) 1 (e (m (Fin.last (n+1))))
      (productScalar e n (Fin.init m)), h] with X hx hi
    change tensorConfig g (n+1) 1 (e (m (Fin.last (n+1))))
      (productScalar e n (Fin.init m)) X = _
    rw [hx]
    change productScalar e n (Fin.init m) (fun i => X (Fin.castAdd 1 i)) = _ at hi
    rw [hi]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    simp only [Fin.init, splitConfig, MeasurableEquiv.coe_mk, Fin.natAdd_zero]
    have heq : (fun i : Fin 1 => X (Fin.natAdd (n+1) i)) =
        (fun _ : Fin 1 => X (Fin.last (n+1))) := by
      funext i
      congr 1
      apply Fin.ext
      simp
    rw [heq]
    congr 1

 theorem TensorPermutationStatement_holds : TensorPermutationStatement := by
  intro g v n π m
  rw [SFLean.Full.W.RESID323.productJet_scalar, SFLean.Full.W.RESID323.productJet_scalar]
  apply Lp.ext
  have h := (SFLean.Full.W.THW018.reindex_measurePreserving g (n+1) π.symm).quasiMeasurePreserving.ae
    (productScalar_ae g (fun k => (v k).1) n m)
  filter_upwards [SFLean.Full.W.THW018.reindexScalar_ae g (n+1) π.symm _, h,
    productScalar_ae g (fun k => (v k).1) n (m ∘ π)] with X hp hl hr
  rw [hp, hl, hr]
  apply Fintype.prod_equiv π.symm
  intro i
  simp [Function.comp_def]

end SFLean.Full.W.RESID407
