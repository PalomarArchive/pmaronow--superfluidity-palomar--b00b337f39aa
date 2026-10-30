module

public import SFLean.W.AMM15.Interpolation

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM15
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM

theorem InterpolationReductionStatement_holds :
    SFLean.Full.Contrib.AMM.InterpolationReductionStatement := by
  intro hbin hlap hg hexit hrare htube s hcut hs hreg
  obtain ⟨Ce, ce, hCe, hce, Re, De, hRe, he⟩ := hexit hlap s hs hreg
  obtain ⟨Cr, cr, hCr, hcr, Rr, Dr, hRr, hr⟩ := hrare hg s hcut hs hreg
  obtain ⟨Ct, hCt, ht⟩ := htube hcut.2.2.2 s hs hreg
  let ke : KernelConstants := ⟨Ce, ce, Re, De, 2⟩
  let kr : KernelConstants := ⟨Cr, cr, Rr, Dr, 2⟩
  have hke : kernelConstantsValid ke := ⟨hCe, hce, by norm_num, hRe⟩
  have hkr : kernelConstantsValid kr := ⟨hCr, hcr, by norm_num, hRr⟩
  have he' := he ke hke le_rfl le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have hr' := hr kr hkr le_rfl le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  let D : ℝ := Ce*Cr*heatCoefficient*Ct^3
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (mul_pos (mul_pos hCe hCr) heatCoefficient_pos) (pow_pos hCt _)
  refine ⟨max Ce (max Cr ((D+1)^2)), min (ce/3) cr, ?_, ?_,
    Rr, (fun t => max (De t) (Dr t)), hRr, ?_⟩
  · exact lt_of_lt_of_le hCe (le_max_left _ _)
  · exact lt_min (div_pos hce (by norm_num)) hcr
  intro k hk hC hc hR hF j hj
  have ht0 : 0 < j.q.t := hj.1.2.2.2.2.2.2.1
  have heF : De j.q.t ≤ k.floor j.q.t := (le_max_left _ _).trans (hF j.q.t ht0)
  have hrF : Dr j.q.t ≤ k.floor j.q.t := (le_max_right _ _).trans (hF j.q.t ht0)
  have hje : kernelJobValid s ke j :=
    ⟨hj.1, hj.2.1, hj.2.2.1, heF.trans hj.2.2.2.1, hj.2.2.2.2⟩
  have hjr : kernelJobValid s kr j :=
    ⟨hj.1, hj.2.1, hj.2.2.1, hrF.trans hj.2.2.2.1, hj.2.2.2.2⟩
  have hXC := he' j hje
  have hXR := hr' j hjr
  have hCrC : Cr ≤ k.C := (le_max_left Cr _).trans ((le_max_right Ce _).trans hC)
  have hcoef : D ≤ (Real.sqrt k.C)^3 :=
    cube_coefficient D k.C hD.le ((le_max_right Cr _).trans ((le_max_right Ce _).trans hC))
  have hce' : 3*k.c ≤ ce := by
    have h := hc.trans (min_le_left _ _)
    linarith
  have hcr' : k.c ≤ kr.c := hc.trans (min_le_right _ _)
  have heps : 0 ≤ epsilon k j.q j.E := epsilon_nonneg k hk j.q hj.1 j.E
  have heps' : epsilon kr j.q j.E ≤ epsilon k j.q j.E :=
    epsilon_mono kr k hkr j.q hj.1 j.E hCrC hcr' (hR j.q.t ht0)
  by_cases hzero : unmarkedKernel s j = 0
  · unfold LocalizedInterpolationStatement
    rw [hzero]
    exact zero_le
  have hpos : 0 < unmarkedKernel s j := pos_iff_ne_zero.mpr hzero
  have hends := unmarked_cutoffs s k j hj (hbin j) hpos
  have hfree : unmarkedKernel s j ≤ freeBridge j.q.geometry 1 (delta j.q)
      (fun _ => j.y) (fun _ => j.z) univ := measure_mono (subset_univ _)
  have hheat := freeBridge_cube j.q.geometry j.q.t ht0 j.y j.z
  have ht' : freeBridge j.q.geometry 1 (3*delta j.q) (fun _ => j.y) (fun _ => j.z) univ ≤
      ENNReal.ofReal Ct * auxiliaryKernel j.q.geometry j.A j.n (3*delta j.q) j.y j.z :=
    ht { k with C := Ct } j le_rfl hj hpos
  have hcub := interpolate_cubes (unmarkedKernel s j)
    (freeBridge j.q.geometry 1 (delta j.q) (fun _ => j.y) (fun _ => j.z) univ)
    (freeBridge j.q.geometry 1 (3*delta j.q) (fun _ => j.y) (fun _ => j.z) univ)
    (auxiliaryKernel j.q.geometry j.A j.n (3*delta j.q) j.y j.z)
    (j.q.t^(-3/2 : ℝ)) Ce Cr heatCoefficient Ct
    (Real.exp (-ce*(j.n:ℝ)^2/j.q.t)) (epsilon kr j.q j.E)
    (Real.rpow_nonneg ht0.le _) hCe.le hCr.le heatCoefficient_pos.le hCt.le
    (Real.exp_pos _).le (epsilon_nonneg kr hkr j.q hj.1 j.E)
    hfree hXC hXR (by convert hheat using 1 <;> congr 2 <;> unfold delta <;> ring) ht'
  have hexp : Real.exp (-ce*(j.n:ℝ)^2/j.q.t) ≤
      Real.exp (3*(-k.c*(j.n:ℝ)^2/j.q.t)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hce'
      (div_nonneg (sq_nonneg (j.n:ℝ)) ht0.le)
    convert neg_le_neg h using 1 <;> ring
  have hscalar : Ce*Cr*heatCoefficient*Ct^3*
      Real.exp (-ce*(j.n:ℝ)^2/j.q.t)*epsilon kr j.q j.E ≤
      (rareFactor k j.q j.E j.n)^3 := by
    rw [rareFactor_cube k j.q j.E j.n heps]
    exact mul_le_mul
      (mul_le_mul hcoef hexp (Real.exp_pos _).le (by positivity))
      heps' (epsilon_nonneg kr hkr j.q hj.1 j.E) (by positivity)
  have hfinal : unmarkedKernel s j ≤ ENNReal.ofReal (rareFactor k j.q j.E j.n) *
      auxiliaryKernel j.q.geometry j.A j.n (3*delta j.q) j.y j.z := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 3)).mp
    simp only [ENNReal.rpow_ofNat, mul_pow]
    refine hcub.trans ?_
    rw [← ENNReal.ofReal_pow (by
      unfold rareFactor
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
        (Real.rpow_nonneg heps _))]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal hscalar) le_rfl zero_le zero_le
  unfold LocalizedInterpolationStatement
  rw [hends.1, hends.2, mul_one, ENNReal.ofReal_one, mul_one]
  exact hfinal

end SFLean.Full.W.AMM15
