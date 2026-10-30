module

public import SFLean.W.DEDUP04.Motion

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.DEDUP04
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.DEDUP04
open SFLean.Full.W.THW036

def tailEmbedding (j : ℕ) : Config j →L[ℝ] Config (j+1) :=
  ContinuousLinearMap.pi (Fin.cons 0 (fun i => ContinuousLinearMap.proj i))

def tailProjection (j : ℕ) : Config (j+1) →L[ℝ] Config j :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i.succ)

theorem tailEmbedding_apply (j : ℕ) (X : Config j) :
    tailEmbedding j X = Fin.cons 0 X := by
  ext i
  cases i using Fin.cases <;> rfl

theorem tailProjection_apply (j : ℕ) (Y : Config (j+1)) :
    tailProjection j Y = Fin.tail Y := rfl

theorem hasFDerivAt_cons {j : ℕ} (y : Point) (X : Config j) :
    HasFDerivAt (fun Z : Config j => Fin.cons y Z) (tailEmbedding j) X := by
  have he : (fun Z : Config j => Fin.cons y Z) =
      fun Z => Fin.cons y (0 : Config j) + tailEmbedding j Z := by
    funext Z
    rw [tailEmbedding_apply]
    ext i
    cases i using Fin.cases <;> simp
  rw [he]
  exact (tailEmbedding j).hasFDerivAt.const_add _

theorem tailEmbedding_coordinate {j : ℕ} (p : Direction j) :
    tailEmbedding j (Pi.single p.1 (Pi.single p.2 1)) =
      Pi.single p.1.succ (Pi.single p.2 1) := by
  rw [tailEmbedding_apply]
  ext i c
  cases i using Fin.cases <;> simp [Pi.single_apply]

theorem tailProjection_head_coordinate {j : ℕ} (c : Fin 3) :
    tailProjection j (Pi.single 0 (Pi.single c 1)) = 0 := by
  ext i d
  simp [tailProjection, Fin.succ_ne_zero]

theorem tailProjection_old_coordinate {j : ℕ} (p : Direction j) :
    tailProjection j (Pi.single p.1.succ (Pi.single p.2 1)) =
      Pi.single p.1 (Pi.single p.2 1) := by
  ext i c
  simp [tailProjection, Pi.single_apply]

theorem fiberMass_hasFDerivAt {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r)
    (w : Orbital) (hw : orbitalValid g w) (X : Config j)
    (hd : ∀ᵐ y ∂pointLaw g,
      DifferentiableAt ℝ (rawInsertion g r w j) (Fin.cons y X)) :
    ∃ D : Config j →L[ℝ] ℝ, HasFDerivAt (fiberMass g r w) D X ∧
      ∀ p : Direction j, D (Pi.single p.1 (Pi.single p.2 1)) =
        2 * ∫ y, rawOrbital g r w X y *
          rawCoordinate g r w j (p.1.succ,p.2) (Fin.cons y X) ∂pointLaw g := by
  let D : Point → Config j →L[ℝ] ℝ := fun y =>
    (2 * rawOrbital g r w X y) •
      ((fderiv ℝ (rawInsertion g r w j) (Fin.cons y X)).comp (tailEmbedding j))
  have hmeas : AEStronglyMeasurable D (pointLaw g) := by
    apply Measurable.aestronglyMeasurable
    have hder : Measurable (fun y => fderiv ℝ (rawInsertion g r w j) (Fin.cons y X)) :=
      (measurable_fderiv ℝ _).comp (by fun_prop)
    have hcomp : Continuous (fun A : Config (j+1) →L[ℝ] ℝ => A.comp (tailEmbedding j)) :=
      (ContinuousLinearMap.compL ℝ (Config j) (Config (j+1)) ℝ).flip
        (tailEmbedding j) |>.continuous
    exact ((continuous_rawOrbital g r w hw.1.continuous).comp
      (continuous_const.prodMk continuous_id)).measurable.const_mul 2 |>.smul
        (hcomp.measurable.comp hder)
  have hdiff : ∀ᵐ y ∂pointLaw g,
      HasFDerivAt (fun Z : Config j => rawOrbital g r w Z y ^ 2) (D y) X := by
    filter_upwards [hd] with y hy
    have hh := (hy.hasFDerivAt.comp X (hasFDerivAt_cons y X)).pow 2
    simpa [rawInsertion, D, two_mul, add_smul] using hh
  obtain ⟨hD, hmass⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip
    (F := fun Z y => rawOrbital g r w Z y^2)
    (bound := fun y => (12/r)*w.value y^2) (s := univ) (x₀ := X)
    (by simp) (Filter.Eventually.of_forall (fun Z =>
      (rawOrbital_sq_integrable g r w hw Z).aestronglyMeasurable))
    (rawOrbital_sq_integrable g r w hw X) hmeas
    (Filter.Eventually.of_forall (fun y => (raw_square_old_lipschitz g hr w y).lipschitzOnWith))
    (hw.2.2.1.const_mul (12/r)) hdiff
  refine ⟨∫ y, D y ∂pointLaw g, hmass, ?_⟩
  intro p
  rw [ContinuousLinearMap.integral_apply hD, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [D, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    tailEmbedding_coordinate, rawCoordinate]
  ring

end SFLean.Full.W.DEDUP04
