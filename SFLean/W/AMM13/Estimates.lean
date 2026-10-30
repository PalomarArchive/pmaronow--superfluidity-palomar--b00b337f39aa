module

public import SFLean.W.AMM13.Cutoff
public import SFLean.W.AMM13.MotionProduct

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AMM13
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AMM13

theorem doubled_bound {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ENNReal.ofReal X*(ENNReal.ofReal Y+ENNReal.ofReal Y) = ENNReal.ofReal (2*X*Y) := by
  rw [← ENNReal.ofReal_add hY hY, ← ENNReal.ofReal_mul hX]
  congr 1
  ring

theorem unmarked_half_bound (s : Spatial) (j : KernelJob) (H : ℝ)
    (hbridge : ∀ g t y z (B : Set SinglePath), geometricRanges g →
      0 < t → t ≤ 1 → MeasurableSet B → TranslationInvariant B →
      freeBridge g 1 (2*t) (fun _ => y) (fun _ => z)
        {w | left (particle w 0) ∈ B ∨ right (particle w 0) ∈ B} ≤
          ENNReal.ofReal (H*t^(-3/2 : ℝ))*(motion t y B+motion t z B))
    (hq : basicRanges j.q) (B : Set SinglePath) (hB : MeasurableSet B)
    (hinv : TranslationInvariant B)
    (hsub : ∀ w, pathEvent s j.q j.E w → left w ∈ B ∨ right w ∈ B) :
    unmarkedKernel s j ≤ ENNReal.ofReal (H*j.q.t^(-3/2 : ℝ))*
      (motion j.q.t j.y B+motion j.q.t j.z B) := by
  apply (measure_mono (s := {w | pathEvent s j.q j.E (particle w 0) ∧
    exitCount (particle w 0) = j.n ∧ 0 < visitsTo j.q.geometry j.A (particle w 0)})
    (t := {w | left (particle w 0) ∈ B ∨ right (particle w 0) ∈ B})
    (fun w hw => hsub _ hw.1)).trans
  exact hbridge j.q.geometry j.q.t j.y j.z B hq.1 hq.2.2.2.2.2.2.1
    hq.2.2.2.2.2.2.2.1 hB hinv

theorem rare_kernel_estimates (hbridge : HalfBridgeDominationStatement)
    (hgauss : GaussianMaximumStatement) (s : Spatial) (hfree : FreeCutoffsStatement s) :
    ∃ H Cg cg : ℝ, 0 < H ∧ 0 < Cg ∧ 0 < cg ∧ ∃ Cr D0 : ℝ → ℝ,
      (∀ t, 0 < Cr t) ∧ ∀ j : KernelJob, basicRanges j.q → alphaWindow s j.q →
        scaleRanges s j.q → D0 j.q.t ≤ density j.q →
        unmarkedKernel s j ≤ ENNReal.ofReal ((2*H)*j.q.t^(-3/2 : ℝ)*
          match j.E with
          | .all => 1
          | .diameter => Cg*Real.exp (-cg/j.q.t)
          | .irregular => Cr j.q.t*density j.q^(-12 : ℝ)) := by
  obtain ⟨H, hH, hb⟩ := hbridge
  obtain ⟨Cg, c, hCg, hc, hg⟩ := hgauss
  obtain ⟨Cr, D0, hCr, hD0, htail⟩ :=
    half_bad_budgets MotionHalfProductStatement_holds s hfree.1
  refine ⟨H, Cg, c/4, hH, hCg, by positivity, Cr, D0, hCr, ?_⟩
  intro j hq ha hs hd
  have ht : 0 < j.q.t := hq.2.2.2.2.2.2.1
  have hD : 0 < density j.q := by linarith [hq.2.2.2.1]
  have hX : 0 ≤ H*j.q.t^(-3/2 : ℝ) := by positivity
  have hCr' : 0 < Cr j.q.t := hCr j.q.t
  cases he : j.E with
  | all =>
    have h := unmarked_half_bound s j H hb hq univ MeasurableSet.univ
      (by intro v w; simp) (by intro w hw; exact Or.inl (mem_univ _))
    letI := AFC.motion_probability j.q.t j.y
    letI := AFC.motion_probability j.q.t j.z
    simpa only [he, measure_univ, ← ENNReal.ofReal_one,
      doubled_bound hX zero_le_one, mul_one, mul_assoc] using h
  | diameter =>
    let B : Set SinglePath := {w | (1/2:ℝ) < pathDiameter w}
    have hB : MeasurableSet B :=
      (isOpen_lt continuous_const AFC.pathDiameter_continuous).measurableSet
    have hInv : TranslationInvariant B := by
      intro v w
      simp only [B, mem_setOf_eq, pathDiameter, diameterOn_translate]
    have h := unmarked_half_bound s j H hb hq B hB hInv (by
      intro w hw
      exact diameter_half_split w (by simpa only [pathEvent, he] using hw))
    have hg' (y : R3) : motion j.q.t y B ≤ ENNReal.ofReal (Cg*Real.exp (-(c/4)/j.q.t)) := by
      simpa only [B, show -c*(1/2:ℝ)^2/j.q.t = -(c/4)/j.q.t by ring] using
        hg j.q.t (1/2) y ht (by norm_num)
    apply h.trans
    calc
      _ ≤ ENNReal.ofReal (H*j.q.t^(-3/2 : ℝ))*
          (ENNReal.ofReal (Cg*Real.exp (-(c/4)/j.q.t))+
            ENNReal.ofReal (Cg*Real.exp (-(c/4)/j.q.t))) :=
        mul_le_mul' le_rfl (add_le_add (hg' j.y) (hg' j.z))
      _ = _ := by
        rw [doubled_bound hX (by positivity)]
        simp only [he]
        congr 1
        ring
  | irregular =>
    have h := unmarked_half_bound s j H hb hq (halfBad s j.q)
      (halfBad_measurable s j.q) (halfBad_translation s j.q) (by
        intro w hw
        exact irregular_half_union s j.q w ht hD hs.1
          (by simpa only [pathEvent, he] using hw))
    have hp (y : R3) := htail j.q.t ht j.q rfl ha hd hs y
    apply h.trans
    calc
      _ ≤ ENNReal.ofReal (H*j.q.t^(-3/2 : ℝ))*
          (ENNReal.ofReal (Cr j.q.t*density j.q^(-12 : ℝ))+
            ENNReal.ofReal (Cr j.q.t*density j.q^(-12 : ℝ))) :=
        mul_le_mul' le_rfl (add_le_add (hp j.y) (hp j.z))
      _ = _ := by
        rw [doubled_bound hX (by positivity)]
        simp only [he]
        congr 1
        ring

end SFLean.Full.W.AMM13
