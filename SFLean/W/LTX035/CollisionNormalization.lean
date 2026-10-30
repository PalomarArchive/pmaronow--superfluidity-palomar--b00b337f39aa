module

public import SFLean.Full.Torus.InsertionNodes
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.LTX035
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem collidesOn_univ_isClosed (p : SlabParams) (η : RowPath p) :
    IsClosed {ω : RowPath p | collidesOn p η ω univ} := by
  let A : Set (RowPath p × Time) :=
    {z | torusDistance (side p) (z.1 z.2) (η z.2) ≤ r p}
  have hA : IsClosed A := by
    apply isClosed_le _ continuous_const
    unfold torusDistance
    fun_prop
  convert isClosedMap_fst_of_compactSpace A hA using 1
  ext ω
  simp only [collidesOn, mem_univ, true_and, mem_ofPred_eq, mem_image, A]
  exact ⟨fun ⟨s, hs⟩ => ⟨(ω, s), hs, rfl⟩,
    fun ⟨⟨ζ, s⟩, hs, hζ⟩ => by
      change ζ = ω at hζ
      subst ζ
      exact ⟨s, hs⟩⟩

theorem rowKernel_failure_le_collision (p : SlabParams) (E : Exposed p)
    (i j k : Row p) (η : RowPath p) :
    rowKernel p E i j {ω | ¬ pass p E i k ω η} ≤
      singleBridge p E i j {ω | ω ∈ widened p E i j ∧ collidesOn p η ω univ} := by
  have hsubset : {ω : RowPath p | ¬ pass p E i k ω η} ⊆
      {ω | collidesOn p η ω univ} := by
    intro ω hω
    have hf : ¬ ∀ s : Time, r p < torusDistance (side p) (ω s) (η s) :=
      fun h => hω (fun _ => h)
    obtain ⟨s, hs⟩ := not_forall.mp hf
    exact ⟨s, mem_univ s, le_of_not_gt hs⟩
  calc
    rowKernel p E i j {ω | ¬ pass p E i k ω η} ≤
        rowKernel p E i j {ω | collidesOn p η ω univ} := measure_mono hsubset
    _ = singleBridge p E i j
        ({ω | collidesOn p η ω univ} ∩ permitted p E i j) :=
      Measure.restrict_apply (collidesOn_univ_isClosed p η).measurableSet
    _ ≤ singleBridge p E i j
        {ω | ω ∈ widened p E i j ∧ collidesOn p η ω univ} := by
      apply measure_mono
      intro ω hω
      exact ⟨⟨hω.2.1, hω.2.2.1⟩, hω.1⟩

theorem zminus_pos (p : SlabParams) : 0 < zminus p := by
  have ht := p.t.property
  have hπ := Real.pi_pos
  unfold zminus
  positivity

theorem CollisionNormalizationStatement_holds :
    SFLean.Full.Torus.CollisionNormalizationStatement := by
  rintro ⟨C, _, hcollision⟩ α0 t ht
  let z : ℝ :=
    0.98*(0.9 : ℝ)^2*((4*Real.pi*t)^(-3/2 : ℝ)*Real.exp (-100/t))^2
  have hz : 0 < z := by
    have hπ := Real.pi_pos
    have htpos := ht.1
    dsimp [z]
    positivity
  let Ct : ℝ := max 1 (C*α0*t^(-3/2 : ℝ)/z)
  have hCt : 0 < Ct := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcoef : C*α0*t^(-3/2 : ℝ) ≤ Ct*z :=
    (div_le_iff₀ hz).1 (le_max_right _ _)
  refine ⟨Ct, hCt, ?_⟩
  intro p hs hα ht' E hv hsep i hi j hj hmass k hk hki l hl hlj η hη
  have hD : 0 < D p := lt_trans (by norm_num) hs.2.2.2.1
  have hδ : 0 ≤ D p^(-1/4 : ℝ) := Real.rpow_nonneg hD.le _
  have hzid : zminus p = z := by simp only [zminus, ht', z]
  have hreal :
      C*p.sc.α0*p.t.val^(-3/2 : ℝ)*D p^(-1/4 : ℝ) ≤
        (Ct*D p^(-1/4 : ℝ))*zminus p := by
    rw [hα, ht', hzid]
    calc
      C*α0*t^(-3/2 : ℝ)*D p^(-1/4 : ℝ) ≤
          (Ct*z)*D p^(-1/4 : ℝ) := mul_le_mul_of_nonneg_right hcoef hδ
      _ = (Ct*D p^(-1/4 : ℝ))*z := by ring
  calc
    rowKernel p E i j {ω | ¬ pass p E i k ω η} ≤
        singleBridge p E i j
          {ω | ω ∈ widened p E i j ∧ collidesOn p η ω univ} :=
      rowKernel_failure_le_collision p E i j k η
    _ ≤ ENNReal.ofReal (C*p.sc.α0*p.t.val^(-3/2 : ℝ)*D p^(-1/4 : ℝ)) :=
      hcollision p hs E hv hsep i hi j hj k hk hki l hl hlj η hη
    _ ≤ ENNReal.ofReal ((Ct*D p^(-1/4 : ℝ))*zminus p) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (Ct*D p^(-1/4 : ℝ))*ENNReal.ofReal (zminus p) :=
      ENNReal.ofReal_mul (mul_nonneg hCt.le hδ)
    _ ≤ ENNReal.ofReal (Ct*D p^(-1/4 : ℝ))*rowKernel p E i j univ :=
      mul_le_mul_right hmass _

end SFLean.Full.W.LTX035
