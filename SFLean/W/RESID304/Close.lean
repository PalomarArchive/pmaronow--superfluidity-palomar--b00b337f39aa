module

public import SFLean.W.RESID304.Kernel
public import SFLean.W.RESID304.Convolution
public import SFLean.Full.Contrib.CFD23.Residuals

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID304
open SFLean.Full.Contrib SFLean.Full.Thermal.Energy
open CFD23

variable {G : Type} [Group G] [Fintype G]

theorem container_convolution (q : SUPC.Job) (hp : parametersValid (CFD.energy q))
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (hW : boundedField W) (t : ℝ)
    (φ : G →* Equiv.Perm (Fin j)) (X : Config j)
    (hLp : MemLp (average φ ((containerFieldKernel q).labelled r j W t) X)
      2 (configLaw (CFD.energy q).geometry j)) :
    ENNReal.ofReal ((Fintype.card G : ℝ)⁻¹) *
        ∑ π : G, ENNReal.ofReal (∫ Z,
          (containerFieldKernel q).labelled r j W t X Z *
            (containerFieldKernel q).labelled r j W t Z (THW079.permuteConfig (φ π) X)
          ∂configLaw (CFD.energy q).geometry j) =
      ENNReal.ofReal (‖hLp.toLp
        (average φ ((containerFieldKernel q).labelled r j W t) X)‖ ^ 2) := by
  let K := (containerFieldKernel q).labelled r j W t
  have h0 := CFD23.containerFieldKernel_nonneg q r j W t
  have hcol (A Z : Config j) (π : G) :
      K Z (THW079.permuteConfig (φ π) A) = K A (THW079.permuteConfig (φ π⁻¹) Z) := by
    dsimp only [K]
    rw [containerKernel_symmetric q hp r j W hW t Z (THW079.permuteConfig (φ π) A)]
    have he := containerKernel_permute q hp r j W hW t (φ π⁻¹)
      (THW079.permuteConfig (φ π) A) Z
    have hi : THW079.permuteConfig (φ π⁻¹) (THW079.permuteConfig (φ π) A) = A := by
      ext i c
      change A ((φ π) ((φ π⁻¹) i)) c = A i c
      rw [map_inv]
      exact congrArg (fun k => A k c) ((φ π).apply_symm_apply i)
    rw [hi] at he
    exact he.symm
  have he := average_convolution φ K (containerKernel_measurable q hp r j W hW t)
    h0 hcol X hLp
  have hn (π : G) : 0 ≤ ∫ Z, K X Z * K Z (THW079.permuteConfig (φ π) X)
      ∂configLaw (CFD.energy q).geometry j :=
    integral_nonneg (fun Z => mul_nonneg (h0 X Z) (h0 Z _))
  dsimp only [K] at he hn
  rw [← ENNReal.ofReal_sum_of_nonneg (fun π _ => hn π),
    ← ENNReal.ofReal_mul (by positivity), he]


theorem ProjectedConvolutionStatement_holds :
    SFLean.Full.Contrib.CFD23.ProjectedConvolutionStatement := by
  intro q hp n _hn _hne b W hW hLp
  apply Filter.Eventually.of_forall
  intro X
  rw [projectedRow, dif_pos (hLp X)]
  cases b with
  | false =>
    let φ : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n+1)) :=
      Equiv.Perm.viaEmbeddingHom (Fin.succEmb n)
    have heq : average φ ((containerFieldKernel q).labelled
        (radius (CFD.energy q)) (n+1) W ((CFD.energy q).T⁻¹/2)) X =
        projectedHalfKernel (CFD.energy q) (containerFieldKernel q) n W false X := by
      funext Y
      dsimp only [average, projectedHalfKernel]
      rw [Fintype.card_perm, Fintype.card_fin]
      rfl
    have ha : MemLp (average φ ((containerFieldKernel q).labelled
        (radius (CFD.energy q)) (n+1) W ((CFD.energy q).T⁻¹/2)) X)
        2 (configLaw (CFD.energy q).geometry (n+1)) := heq.symm ▸ hLp X
    have hc := container_convolution q hp (radius (CFD.energy q)) (n+1) W hW
      ((CFD.energy q).T⁻¹/2) φ X ha
    have hr : ha.toLp _ = (hLp X).toLp
        (projectedHalfKernel (CFD.energy q) (containerFieldKernel q) n W false X) := by
      apply Lp.ext
      filter_upwards [ha.coeFn_toLp, (hLp X).coeFn_toLp] with Y hY hY'
      rw [hY, hY']
      exact congrFun heq Y
    rw [hr] at hc
    simp only [Fintype.card_perm, Fintype.card_fin] at hc
    exact hc
  | true =>
    let φ : Equiv.Perm (Fin (n+1)) →* Equiv.Perm (Fin (n+1)) := MonoidHom.id _
    have heq : average φ ((containerFieldKernel q).labelled
        (radius (CFD.energy q)) (n+1) W ((CFD.energy q).T⁻¹/2)) X =
        projectedHalfKernel (CFD.energy q) (containerFieldKernel q) n W true X := by
      funext Y
      dsimp only [average, projectedHalfKernel]
      rw [Fintype.card_perm, Fintype.card_fin]
      rfl
    have ha : MemLp (average φ ((containerFieldKernel q).labelled
        (radius (CFD.energy q)) (n+1) W ((CFD.energy q).T⁻¹/2)) X)
        2 (configLaw (CFD.energy q).geometry (n+1)) := heq.symm ▸ hLp X
    have hc := container_convolution q hp (radius (CFD.energy q)) (n+1) W hW
      ((CFD.energy q).T⁻¹/2) φ X ha
    have hr : ha.toLp _ = (hLp X).toLp
        (projectedHalfKernel (CFD.energy q) (containerFieldKernel q) n W true X) := by
      apply Lp.ext
      filter_upwards [ha.coeFn_toLp, (hLp X).coeFn_toLp] with Y hY hY'
      rw [hY, hY']
      exact congrFun heq Y
    rw [hr] at hc
    simp only [Fintype.card_perm, Fintype.card_fin] at hc
    exact hc

end SFLean.Full.W.RESID304
