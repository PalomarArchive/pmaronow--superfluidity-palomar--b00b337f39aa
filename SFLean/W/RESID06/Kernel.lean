module

public import SFLean.Full.Contrib.RESID06.NativeHeat
public import SFLean.W.AFD08.Rows
public import SFLean.Full.Contrib.CC01.HalfTrace.IntegralAction

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID06
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID06
open SFLean.Full.Thermal.Energy

theorem measurable_rawKernel (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) :
    Measurable (fun XY : Config J × Config J => AFD08.rawRow q J W XY.1 XY.2) :=
  Complex.measurable_ofReal.comp (AFD08.measurable_halfWeight q J W hW).ennreal_toReal

theorem rawKernel_bound (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) :
    ∃ B : ℝ, 0 < B ∧ ∀ XY : Config J × Config J,
      ‖AFD08.rawRow q J W XY.1 XY.2‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := AFD08.halfWeight_bound q J W hW
  refine ⟨B, hB, fun XY => ?_⟩
  simp only [AFD08.rawRow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb XY.1 XY.2)).trans_eq
    (ENNReal.toReal_ofReal hB.le)

theorem rawKernel_pair_integrable (q : SUPT.Job) (J : ℕ)
    (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W)
    (f g : Scalar (energy q).geometry J) :
    Integrable (fun XY : Config J × Config J =>
      star (g XY.1) * AFD08.rawRow q J W XY.1 XY.2 * f XY.2)
      ((configLaw (energy q).geometry J).prod (configLaw (energy q).geometry J)) := by
  let : IsFiniteMeasure (configLaw (energy q).geometry J) :=
    THW018.torusConfig_finite (SUPT.length q) J
  obtain ⟨B, _, hb⟩ := rawKernel_bound q J W hW
  have hf : Integrable f (configLaw (energy q).geometry J) :=
    (Lp.memLp f).integrable (by norm_num)
  have hg : Integrable g (configLaw (energy q).geometry J) :=
    (Lp.memLp g).integrable (by norm_num)
  apply ((hg.norm.mul_prod hf.norm).const_mul B).mono'
  · exact (((continuous_star.measurable.comp
      ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).mul
      (measurable_rawKernel q J W hW)).mul
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).aestronglyMeasurable
  · apply ae_of_all
    intro XY
    simp only [norm_mul, norm_star]
    nlinarith [mul_le_mul_of_nonneg_left (hb XY) (norm_nonneg (g XY.1)),
      norm_nonneg (f XY.2)]

theorem native_heat_represents_of_pairing (h : NativeFieldHeatPairingStatement)
    (hFK : SUPT.ScalarFKStatement)
    (q : SUPT.Job) (hp : parametersValid (energy q))
    (J : ℕ) (hJ : 0 < J) (hJN : J ≤ q.N)
    (hn : nonzeroSector (energy q).geometry (radius (energy q)) J)
    (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W)
    [CompleteSpace (nativeCarrier q J)]
    (K : Thermal.Sandwich.Hamiltonian (nativeCarrier q J) ℕ)
    (hK : Thermal.Sandwich.HeatRegular K) (hbasis : NativeEigenbasis q J W K)
    (f : nativeCarrier q J) :
    ∀ᵐ X ∂configLaw (energy q).geometry J,
      ((Thermal.Sandwich.heat K (1 / (2 * q.T.val)) f).val) X =
        ∫ Y, ((halfWeight q J W X Y).toReal : ℂ) * f.val Y
          ∂configLaw (energy q).geometry J := by
  let : IsFiniteMeasure (configLaw (energy q).geometry J) :=
    THW018.torusConfig_finite (SUPT.length q) J
  obtain ⟨B, _, hB⟩ := rawKernel_bound q J W hW
  let k : Config J × Config J → ℂ := fun XY => AFD08.rawRow q J W XY.1 XY.2
  have hk : Measurable k := measurable_rawKernel q J W hW
  have hm := CC01.HalfTrace.bounded_kernel_action_memLp k hk B hB f.val
  have heq : hm.toLp _ = (Thermal.Sandwich.heat K (1 / (2 * q.T.val)) f).val := by
    apply ext_inner_left ℂ
    intro g
    rw [CC01.HalfTrace.bounded_kernel_action_pairing k hk B hB f.val g
      (rawKernel_pair_integrable q J W hW f.val g)]
    exact h hFK q hp J hJ hJN hn W hW K hK hbasis f g
  exact heq ▸ hm.coeFn_toLp

end SFLean.Full.W.RESID06
