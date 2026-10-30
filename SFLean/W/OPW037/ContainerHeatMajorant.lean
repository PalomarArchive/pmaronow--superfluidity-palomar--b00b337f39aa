module

public import SFLean.Full.Operators.Heat
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped ENNReal Topology BigOperators
open SFLean.Full.Operators

namespace SFLean.Full.W.OPW037

/-- Enlarging the form domain can only decrease its min–max levels. -/
theorem minmax_mono_domain {J H : Type*}
    [NormedAddCommGroup J] [NormedSpace ℂ J] [NormedAddCommGroup H]
    (s : J → H) (D E : Set J) (q : J → ℝ) (hDE : D ⊆ E) (k : ℕ) :
    minmax s E q k ≤ minmax s D q k := by
  unfold minmax
  refine le_sInf ?_
  rintro r ⟨F, hfin, hdim, hFD, rfl⟩
  exact sInf_le ⟨F, hfin, hdim, hFD.trans hDE, rfl⟩

/-- A finite lower energy bound controls the heat weight, including an infinite level. -/
theorem heatWeight_le_of_coe_le {t x : ℝ} {e : EReal}
    (ht : 0 ≤ t) (hxe : (x : EReal) ≤ e) :
    heatWeight t e ≤ ENNReal.ofReal (Real.exp (-t * x)) := by
  induction e using EReal.rec with
  | bot => exact ((EReal.bot_lt_coe x).not_ge hxe).elim
  | coe y =>
      simp only [heatWeight, EReal.coe_ne_top, EReal.coe_ne_bot, ↓reduceIte,
        EReal.toReal_coe]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (EReal.coe_le_coe_iff.mp hxe) (neg_nonpos.mpr ht)
  | top => simp [heatWeight]

/-- Sum the cube spectral comparison after enlarging the container domain. -/
theorem ContainerHeatMajorantStatement_holds :
    SFLean.Full.Operators.ContainerHeatMajorantStatement := by
  intro henum hlevel hdomain N hN U a R t hR hUR ht
  obtain ⟨e, he⟩ := henum N hN R hR
  have hDE := hdomain N U (cube R) a hUR
  unfold heatSum
  calc
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (-t * freeCubeEnergy N R (e k))) := by
      apply ENNReal.tsum_le_tsum
      intro k
      apply heatWeight_le_of_coe_le ht.le
      exact (hlevel N hN R a hR e he k).trans
        (minmax_mono_domain scalar _ _ kinetic hDE k)
    _ = freeCubeHeat N R t :=
      e.tsum_eq (fun k => ENNReal.ofReal (Real.exp (-t * freeCubeEnergy N R k)))

end SFLean.Full.W.OPW037
