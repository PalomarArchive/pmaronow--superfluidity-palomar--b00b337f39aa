module

public import SFLean.W.WRX013.ContinuousDerivative
public import SFLean.Full.Response.MomentumNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW007.TorusInjective
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.WRX013
open SFLean.Full.Operators SFLean.Full.Response SFLean.Full.Defs

def diagonalDirection (N : ℕ) (b : Fin 3) : Lift N :=
  fun _ => Pi.single b 1

theorem diagonalDirection_sum (N : ℕ) (b : Fin 3) :
    diagonalDirection N b = ∑ j : Fin N, Pi.single j (Pi.single b 1) := by
  classical
  exact (Finset.univ_sum_single (diagonalDirection N b)).symm

theorem project_diagonalLine {N : ℕ} {L : Length} (X : Configuration N L)
    (b : Fin 3) (s : ℝ) :
    project N L (representative N L X - s • diagonalDirection N b) =
      Paths.translate N L (-coordinateVector b s) X := by
  classical
  funext i c
  have he := congrFun (congrFun (OAI.HardSphere.project_representative N L X) i) c
  change ((representative N L X i c : ℝ) : AddCircle L.val) = X i c at he
  by_cases hc : c = b
  · subst c
    simp [project, diagonalDirection, Paths.translate, coordinateVector, he, sub_eq_add_neg]
  · simp [project, diagonalDirection, Paths.translate, coordinateVector, hc, he]

theorem smooth_diagonal_derivative {N : ℕ} {L : Length}
    {f : Configuration N L → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => f (project N L Y)))
    (X : Configuration N L) (b : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => f (Paths.translate N L (-coordinateVector b s) X))
      (-∑ j : Fin N, torusDerivative N L f (j, b)
        (Paths.translate N L (-coordinateVector b t) X)) t := by
  have he : HasDerivAt (fun s : ℝ => representative N L X - s • diagonalDirection N b)
      (-diagonalDirection N b) t := by
    simpa using ((hasDerivAt_id t).smul_const (diagonalDirection N b)).const_sub
      (representative N L X)
  have hd := (hf.differentiable (by simp)
    (representative N L X - t • diagonalDirection N b)).hasFDerivAt.comp_hasDerivAt t he
  change HasDerivAt
    (fun s => f (project N L (representative N L X - s • diagonalDirection N b)))
    ((fderiv ℝ (fun Y : Lift N => f (project N L Y))
      (representative N L X - t • diagonalDirection N b)) (-diagonalDirection N b)) t at hd
  simp_rw [project_diagonalLine] at hd
  convert hd using 1
  rw [map_neg, diagonalDirection_sum, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have h := OAI.HardSphere.coordDerivative_project f (j, b)
    (representative N L X - t • diagonalDirection N b)
  change torusDerivative N L f (j, b)
    (project N L (representative N L X - t • diagonalDirection N b)) = _ at h
  rw [project_diagonalLine] at h
  rw [← diagonalDirection_sum]
  exact h

theorem continuous_diagonalTranslation (N : ℕ) (L : Length) (b : Fin 3) :
    Continuous (fun q : ℝ × Configuration N L =>
      Paths.translate N L (-coordinateVector b q.1) q.2) := by
  classical
  apply continuous_pi
  intro i
  apply continuous_pi
  intro c
  by_cases hc : c = b
  · simp only [Paths.translate, coordinateVector, PiLp.neg_apply, hc, ite_true]
    fun_prop
  · simp only [Paths.translate, coordinateVector, PiLp.neg_apply,
      hc, ite_false, neg_zero, AddCircle.coe_zero, add_zero]
    fun_prop

def translatedContinuous {N : ℕ} {L : Length}
    (f : C(Configuration N L, ℂ)) (b : Fin 3) (s : ℝ) : C(Configuration N L, ℂ) :=
  ⟨fun X => f (Paths.translate N L (-coordinateVector b s) X),
    f.continuous.comp ((continuous_diagonalTranslation N L b).comp
      (continuous_const.prodMk continuous_id))⟩

theorem continuous_translatedContinuous {N : ℕ} {L : Length}
    (f : C(Configuration N L, ℂ)) (b : Fin 3) :
    Continuous (translatedContinuous f b) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp (continuous_diagonalTranslation N L b)

theorem translation_preserving (N : ℕ) (L : Length) (z : R3) :
    MeasurePreserving (Paths.translate N L z) (torusLaw N L) (torusLaw N L) := by
  simp only [SFLean.Full.Operators.Fix.Reuse.OPW007.torusLaw_eq_donor]
  exact measurePreserving_pi _ _ (fun _ : Fin N =>
    measurePreserving_pi _ _ (fun c : Fin 3 =>
      measurePreserving_add_right (MeasureSpace.volume : Measure (AddCircle L.val))
        (z c : AddCircle L.val)))

theorem smoothTranslation_derivative {N : ℕ} {L : Length}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (hU : IsTranslation U)
    (f : Configuration N L → ℂ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => f (project N L Y)))
    (h0 : MemLp f 2 (torusLaw N L))
    (hg : ∀ p, MemLp (torusDerivative N L f p) 2 (torusLaw N L)) (b : Fin 3) :
    HasDerivAt (fun s => U (coordinateVector b s) (h0.toLp f))
      (-∑ j : Fin N, (hg (j, b)).toLp (torusDerivative N L f (j, b))) 0 := by
  let : BorelSpace (Configuration N L) := Pi.borelSpace
  let : IsFiniteMeasure (torusLaw N L) := by
    rw [SFLean.Full.Operators.Fix.Reuse.OPW007.torusLaw_eq_donor]
    infer_instance
  let fC : C(Configuration N L, ℂ) :=
    ⟨f, OAI.HardSphere.continuous_of_continuous_lift hf.continuous⟩
  let dC (j : Fin N) : C(Configuration N L, ℂ) :=
    ⟨torusDerivative N L f (j, b), OAI.HardSphere.continuous_coordDerivative hf (j, b)⟩
  let F : ℝ → C(Configuration N L, ℂ) := translatedContinuous fC b
  let G : ℝ → C(Configuration N L, ℂ) := fun s =>
    -∑ j : Fin N, translatedContinuous (dC j) b s
  have hG : Continuous G :=
    (continuous_finsetSum _ (fun j _ => continuous_translatedContinuous (dC j) b)).neg
  have hC : HasDerivAt F (G 0) 0 := by
    apply continuousMap_hasDerivAt F G 0 hG.continuousAt
    intro t X
    convert smooth_diagonal_derivative hf X b t using 1 <;>
      simp [F, G, translatedContinuous, fC, dC, ContinuousMap.sum_apply]
    rfl
  let A := ContinuousMap.toLp 2 (torusLaw N L) ℝ (E := ℂ)
  have hd := A.hasFDerivAt.comp_hasDerivAt 0 hC
  have hEq (s : ℝ) : U (coordinateVector b s) (h0.toLp f) = A (F s) := by
    apply Lp.ext
    exact (hU.1 (coordinateVector b s) (h0.toLp f)).trans
      (((translation_preserving N L (-coordinateVector b s)).quasiMeasurePreserving.ae_eq_comp
        h0.coeFn_toLp).trans
          (ContinuousMap.coeFn_toLp (p := 2) (torusLaw N L) (𝕜 := ℝ) (F s)).symm)
  have hgrad (j : Fin N) : A (translatedContinuous (dC j) b 0) =
      (hg (j, b)).toLp (torusDerivative N L f (j, b)) := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (torusLaw N L) (𝕜 := ℝ)
      (translatedContinuous (dC j) b 0), (hg (j, b)).coeFn_toLp] with X hX hY
    rw [hX, hY]
    change torusDerivative N L f (j, b) (Paths.translate N L (-coordinateVector b 0) X) =
      torusDerivative N L f (j, b) X
    congr 1
    funext i c
    simp [Paths.translate, coordinateVector]
  convert hd using 1
  · funext s
    exact hEq s
  · change -∑ j : Fin N, (hg (j, b)).toLp (torusDerivative N L f (j, b)) =
      A (-∑ j : Fin N, translatedContinuous (dC j) b 0)
    rw [map_neg, map_sum]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => (hgrad j).symm)

theorem SmoothTranslationDerivativeStatement_holds :
    SFLean.Full.Response.SmoothTranslationDerivativeStatement := by
  intro N L a U hU u hu b
  rcases hu with ⟨f, hf, _hc, _hs, _hperm, h0, hg, rfl⟩
  exact smoothTranslation_derivative U hU f hf h0 hg b

end SFLean.Full.W.WRX013
