module

public import SFLean.W.THW079.Product

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW079

open Thermal.Energy

theorem pointLaw_sigmaFinite (g : Geometry) : SigmaFinite (pointLaw g) := by
  cases g <;> dsimp only [pointLaw, euclideanLaw, realLaw] <;> infer_instance

theorem configLaw_sigmaFinite (g : Geometry) (n : ℕ) : SigmaFinite (configLaw g n) := by
  let _ := pointLaw_sigmaFinite g
  dsimp only [configLaw]
  infer_instance

def splitConfig (n k : ℕ) : Config (n+k) ≃ᵐ Config n × Config k where
  toFun X := (fun i => X (Fin.castAdd k i), fun i => X (Fin.natAdd n i))
  invFun X := Fin.addCases X.1 X.2
  left_inv X := by
    funext i
    induction i using Fin.addCases <;> simp
  right_inv X := by ext <;> simp
  measurable_toFun := by
    change Measurable (fun X : Config (n+k) =>
      (fun i => X (Fin.castAdd k i), fun i => X (Fin.natAdd n i)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun X : Config n × Config k =>
      (Fin.addCases X.1 X.2 : Config (n+k)))
    apply Measurable.of_eval
    intro i
    induction i using Fin.addCases with
    | left i => simp only [Fin.addCases_left]; fun_prop
    | right i => simp only [Fin.addCases_right]; fun_prop

theorem splitConfig_preserving (g : Geometry) (n k : ℕ) :
    MeasurePreserving (splitConfig n k) (configLaw g (n+k))
      ((configLaw g n).prod (configLaw g k)) := by
  let _ := pointLaw_sigmaFinite g
  apply MeasurePreserving.symm (splitConfig n k).symm
  have hj := (measurePreserving_piCongrLeft
      (fun _ : Fin (n+k) => pointLaw g) (finSumFinEquiv (m := n) (n := k))).comp
    (measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Fin n ⊕ Fin k => pointLaw g))
  convert hj using 1
  · funext X i
    induction i using Fin.addCases <;>
      simp [splitConfig, MeasurableEquiv.coe_piCongrLeft,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.piCongrLeft_apply]
  · rfl
  · rfl

def permuteConfig {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Config n) : Config n :=
  fun i => X (π i)

theorem permuteConfig_preserving (g : Geometry) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (permuteConfig π) (configLaw g n) (configLaw g n) := by
  let _ := pointLaw_sigmaFinite g
  have hp := measurePreserving_piCongrLeft (fun _ : Fin n => pointLaw g) π.symm
  convert hp using 1
  · funext X i
    simp [permuteConfig, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  · rfl
  · rfl

def permutationCLM (g : Geometry) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Scalar g n →L[ℂ] Scalar g n :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (permuteConfig_preserving g π)).toContinuousLinearMap

theorem coe_permutationCLM (g : Geometry) {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : Scalar g n) :
    permutationCLM g π f =ᵐ[configLaw g n] fun X => f (permuteConfig π X) :=
  Lp.coeFn_compMeasurePreserving f (permuteConfig_preserving g π)

theorem norm_permutationCLM (g : Geometry) {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : Scalar g n) : ‖permutationCLM g π f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (permuteConfig_preserving g π)

theorem scalar_permutation_invariant (g : Geometry) (r : ℝ) (n : ℕ) (O : Set Point)
    (u : Jet g n) (hu : u ∈ formDomain g r n O true) (π : Equiv.Perm (Fin n)) :
    permutationCLM g π u.1 = u.1 := by
  have hclosed : IsClosed {v : Jet g n | permutationCLM g π v.1 = v.1} :=
    isClosed_eq ((permutationCLM g π).continuous.comp continuous_fst) continuous_fst
  apply closure_minimal (t := {v : Jet g n | permutationCLM g π v.1 = v.1})
    (s := smoothCore g r n O true) ?_ hclosed hu
  rintro v ⟨f, _, _, _, _, hb, hf, hd, rfl⟩
  apply Lp.ext
  have ht : ∀ᵐ X ∂configLaw g n, (hf.toLp f) X = f X := hf.coeFn_toLp
  have hp : ∀ᵐ X ∂configLaw g n, (hf.toLp f) (permuteConfig π X) = f (permuteConfig π X) :=
    (permuteConfig_preserving g π).quasiMeasurePreserving.tendsto_ae.eventually ht
  filter_upwards [coe_permutationCLM g π (hf.toLp f), ht, hp] with X hX hfX hpX
  rw [hX, hfX, hpX]
  exact hb rfl π X

def tensorConfig (g : Geometry) (n k : ℕ) (h : Scalar g k) :
    Scalar g n →L[ℂ] Scalar g (n+k) := by
  letI := configLaw_sigmaFinite g n
  letI := configLaw_sigmaFinite g k
  exact (Lp.compMeasurePreservingₗᵢ ℂ _ (splitConfig_preserving g n k)).toContinuousLinearMap.comp
    (tensorRight h)

theorem coe_tensorConfig (g : Geometry) (n k : ℕ) (h : Scalar g k) (f : Scalar g n) :
    tensorConfig g n k h f =ᵐ[configLaw g (n+k)] fun X =>
      f (fun i => X (Fin.castAdd k i)) * h (fun i => X (Fin.natAdd n i)) := by
  let _ := configLaw_sigmaFinite g n
  let _ := configLaw_sigmaFinite g k
  exact (Lp.coeFn_compMeasurePreserving (tensorScalar f h) (splitConfig_preserving g n k)).trans
    ((splitConfig_preserving g n k).quasiMeasurePreserving.tendsto_ae.eventually
      (coe_tensorScalar f h))

theorem norm_tensorConfig (g : Geometry) (n k : ℕ) (h : Scalar g k) (f : Scalar g n) :
    ‖tensorConfig g n k h f‖ = ‖f‖ * ‖h‖ := by
  let _ := configLaw_sigmaFinite g n
  let _ := configLaw_sigmaFinite g k
  change ‖Lp.compMeasurePreserving _ (splitConfig_preserving g n k) (tensorScalar f h)‖ = _
  rw [Lp.norm_compMeasurePreserving, norm_tensorScalar]

def tensorJet (g : Geometry) (n k : ℕ) (u : Jet g n) (v : Jet g k) : Jet g (n+k) :=
  (tensorConfig g n k v.1 u.1, fun p =>
    Fin.addCases
      (fun i => tensorConfig g n k v.1 (u.2 (i, p.2)))
      (fun i => tensorConfig g n k (v.2 (i, p.2)) u.1) p.1)

theorem kinetic_tensorJet (g : Geometry) (n k : ℕ) (u : Jet g n) (v : Jet g k) :
    kinetic (tensorJet g n k u v) = kinetic u * ‖v.1‖ ^ 2 + kinetic v * ‖u.1‖ ^ 2 := by
  simp only [kinetic, tensorJet, Fintype.sum_prod_type, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right, norm_tensorConfig, mul_pow]
  simp only [← Finset.sum_mul]
  congr 1
  simp only [mul_comm, Finset.mul_sum]

theorem kinetic_tensorJet_normalized (g : Geometry) (n k : ℕ)
    (u : Jet g n) (v : Jet g k) (hv : ‖v.1‖ = 1) :
    kinetic (tensorJet g n k u v) = kinetic u + kinetic v * ‖u.1‖ ^ 2 := by
  rw [kinetic_tensorJet, hv, one_pow, mul_one]

end SFLean.Full.W.THW079
