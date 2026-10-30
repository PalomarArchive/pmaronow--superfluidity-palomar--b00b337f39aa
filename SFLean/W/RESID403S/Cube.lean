module

public import SFLean.W.RESID403S.Cells
public import SFLean.W.RESID307.Core

@[expose] public section

noncomputable section
open MeasureTheory Set Function
open scoped ContDiff BigOperators

namespace SFLean.Full.W.RESID403S
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.OPW020

def translatedConfig (N : ℕ) (c : Point) (l : ℝ)
    (x : Fin (N * 3) → ℝ) : Config N :=
  THW002.configEquiv N (THW002.flatCenter N c l + x)

theorem translatedConfig_preserving (N : ℕ) (c : Point) {l : ℝ} (hl : 0 < l) :
    MeasurePreserving (translatedConfig N c l) (cubeMeasure (N * 3) (l / 2))
      (cubeLaw N c l) := by
  have ht := (measurePreserving_add_left (standardLaw (Fin (N * 3) → ℝ))
    (THW002.flatCenter N c l)).restrict_preimage
      (THW002.realScaledCube_isCompact (N * 3) (THW002.flatCenter N c l) (l / 2)).measurableSet
  have hpre : (fun x => THW002.flatCenter N c l + x) ⁻¹'
      THW002.realScaledCube (N * 3) (THW002.flatCenter N c l) (l / 2) =
      realScaledCube (N * 3) 0 (l / 2) := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      refine ⟨y, hy, ?_⟩
      simpa only [zero_add] using add_left_cancel he
    · rintro ⟨y, hy, he⟩
      refine ⟨y, hy, ?_⟩
      simpa only [zero_add] using congrArg (fun z => THW002.flatCenter N c l + z) he
  rw [hpre] at ht
  exact (THW002.configCube_preserving N c hl).comp ht

def cubePull (N : ℕ) (c : Point) {l : ℝ} (hl : 0 < l) :
    CubeScalar N c l →ₗᵢ[ℂ] Lp ℂ 2 (cubeMeasure (N * 3) (l / 2)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (translatedConfig N c l)
    (translatedConfig_preserving N c hl)

theorem translatedConfig_derivative (N : ℕ) (c : Point) (l : ℝ)
    (f : Config N → ℂ) (hf : ContDiff ℝ ∞ f)
    (k : Fin (N * 3)) (x : Fin (N * 3) → ℝ) :
    complexDerivative (f ∘ translatedConfig N c l) k x =
      derivative N f (finProdFinEquiv.symm k) (translatedConfig N c l x) := by
  have ht := (hasFDerivAt_id (𝕜 := ℝ) x).const_add (THW002.flatCenter N c l)
  have he := (((hf.differentiable (by simp) _).hasFDerivAt.comp _
    (THW002.configEquiv N).hasFDerivAt).comp x ht).fderiv
  unfold complexDerivative
  change fderiv ℝ (fun y => f (THW002.configEquiv N (THW002.flatCenter N c l + y))) x
    (Pi.single k 1) = _
  simp only [Function.comp_def, id_eq] at he
  rw [he]
  change fderiv ℝ f _ (THW002.configEquiv N (Pi.single k 1)) = _
  rw [THW002.configEquiv_single]
  rfl

def cubeCoordinates (N : ℕ) (c : Point) {l : ℝ} (hl : 0 < l) (n : ℕ) :
    CubeJet N c l →L[ℂ] (Fin (n ^ (N * 3)) → ℂ) :=
  (cellCoordinates (l / 2) n).comp
    ((cubePull N c hl).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℂ (CubeScalar N c l) (Direction N → CubeScalar N c l)))

theorem cubeCoordinates_smooth_bound {N : ℕ} [NeZero N]
    (c : Point) {l : ℝ} (hl : 0 < l) {n : ℕ} (hn : 0 < n)
    (f : Config N → ℂ) (hf : ContDiff ℝ ∞ f)
    (hm : MemLp f 2 (cubeLaw N c l))
    (hd : ∀ p, MemLp (derivative N f p) 2 (cubeLaw N c l)) :
    ‖hm.toLp f‖ ^ 2 ≤ l ^ 2 / (n : ℝ) ^ 2 *
      (∑ p, ‖(hd p).toLp (derivative N f p)‖ ^ 2) +
      ∑ j, ‖cubeCoordinates N c hl n
        (hm.toLp f, fun p => (hd p).toLp (derivative N f p)) j‖ ^ 2 := by
  let : NeZero (N * 3) := ⟨Nat.mul_ne_zero (NeZero.ne N) (by decide)⟩
  let F := f ∘ translatedConfig N c l
  have hF : ContDiff ℝ ∞ F :=
    hf.comp ((THW002.configEquiv N).contDiff.comp (contDiff_const.add contDiff_id))
  have hFm : MemLp F 2 (cubeMeasure (N * 3) (l / 2)) :=
    hm.comp_measurePreserving (translatedConfig_preserving N c hl)
  have hFd (k : Fin (N * 3)) :
      MemLp (complexDerivative F k) 2 (cubeMeasure (N * 3) (l / 2)) := by
    have heq : complexDerivative F k =
        derivative N f (finProdFinEquiv.symm k) ∘ translatedConfig N c l :=
      funext (translatedConfig_derivative N c l f hf k)
    rw [heq]
    exact (hd _).comp_measurePreserving (translatedConfig_preserving N c hl)
  have hval : hFm.toLp F = cubePull N c hl (hm.toLp f) := rfl
  have hgrad (k : Fin (N * 3)) :
      (hFd k).toLp (complexDerivative F k) =
        cubePull N c hl ((hd (finProdFinEquiv.symm k)).toLp
          (derivative N f (finProdFinEquiv.symm k))) := by
    exact MemLp.toLp_congr (hFd k)
      ((hd _).comp_measurePreserving (translatedConfig_preserving N c hl))
      (Filter.Eventually.of_forall (translatedConfig_derivative N c l f hf k))
  have hsum : (∑ k, ‖(hFd k).toLp (complexDerivative F k)‖ ^ 2) =
      ∑ p, ‖(hd p).toLp (derivative N f p)‖ ^ 2 := by
    simp_rw [hgrad, (cubePull N c hl).norm_map]
    exact (finProdFinEquiv (m := N) (n := 3)).symm.sum_comp
      (fun p => ‖(hd p).toLp (derivative N f p)‖ ^ 2)
  have hb := cellCoordinates_bound (show 0 < l / 2 by positivity) hn F hF hFm hFd
  rw [hval, (cubePull N c hl).norm_map, hsum] at hb
  have hcoef : 4 * (l / 2) ^ 2 / (n : ℝ) ^ 2 = l ^ 2 / (n : ℝ) ^ 2 := by ring
  rw [hcoef] at hb
  exact hb

theorem cubeCoordinates_bound {N : ℕ} [NeZero N]
    (c : Point) {l : ℝ} (hl : 0 < l) {n : ℕ} (hn : 0 < n)
    (u : CubeJet N c l) (hu : u ∈ cubeH1 N c l) :
    ‖u.1‖ ^ 2 ≤ l ^ 2 / (n : ℝ) ^ 2 * (∑ p, ‖u.2 p‖ ^ 2) +
      ∑ j, ‖cubeCoordinates N c hl n u j‖ ^ 2 := by
  have hc : IsClosed {u : CubeJet N c l |
      ‖u.1‖ ^ 2 ≤ l ^ 2 / (n : ℝ) ^ 2 * (∑ p, ‖u.2 p‖ ^ 2) +
        ∑ j, ‖cubeCoordinates N c hl n u j‖ ^ 2} :=
    isClosed_le (continuous_fst.norm.pow 2)
      (((continuous_finsetSum _ (fun p _ =>
        (((continuous_apply p).comp continuous_snd).norm.pow 2))).const_mul _).add
        (continuous_finsetSum _ (fun j _ =>
          (((continuous_apply j).comp (cubeCoordinates N c hl n).continuous).norm.pow 2))))
  apply closure_minimal (t := {u : CubeJet N c l |
      ‖u.1‖ ^ 2 ≤ l ^ 2 / (n : ℝ) ^ 2 * (∑ p, ‖u.2 p‖ ^ 2) +
        ∑ j, ‖cubeCoordinates N c hl n u j‖ ^ 2}) ?_ hc hu
  rintro _ ⟨f, hf, hm, hd, rfl⟩
  exact cubeCoordinates_smooth_bound c hl hn f hf hm hd

end SFLean.Full.W.RESID403S
