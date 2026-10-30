module

public import SFLean.W.ACAL25.Geometry
public import SFLean.W.ACAL25.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Abs

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace SFLean.Full.W.ACAL25
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Fix2.THM1

theorem chi_abs_smooth (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => chi |t|) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    have he : (fun t : ℝ => chi |t|) =ᶠ[𝓝 0] (fun _ => 1) := by
      filter_upwards [(continuous_abs.tendsto 0).eventually
        (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1/3))] with t ht
      exact hc.2.2.1 _ (by simpa only [abs_abs] using ht.le)
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact hc.1.contDiffAt.comp t (contDiffAt_abs ht)

theorem coordinateCutoff_smooth (g : Geometry) (hg : geometryValid g)
    (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi) (v : Site) (c : Fin 3) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Point => chi (coordinateDistance g x (sitePoint v) c)) := by
  cases g with
  | container U =>
    exact (chi_abs_smooth chi hc).comp (by fun_prop)
  | torus L =>
    have hL : 1 < L.val := by
      obtain ⟨K, hK, he⟩ := hg.1
      rw [he]
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 100) hK)
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : coordinateDistance (.torus L) x (sitePoint v) c < 1/2
    · let n : ℤ := round (L.val⁻¹*(x c-(v c : ℝ)))
      let f : Point → ℝ := fun y => y c-(v c : ℝ)-(n : ℝ)*L.val
      have hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f := by dsimp [f]; fun_prop
      have ha : |f x| < L.val/2 := by
        have hh : |f x| < 1/2 := by
          simpa only [coordinateDistance, sitePoint, coordinateDistance_lift, f, n] using hx
        linarith
      have he : (fun y : Point => chi (coordinateDistance (.torus L) y (sitePoint v) c))
          =ᶠ[𝓝 x] (fun y => chi |f y|) := by
        filter_upwards [(hf.continuous.abs.tendsto x).eventually (gt_mem_nhds ha)] with y hy
        congr 1
        have heq : (f y : AddCircle L.val) = (y c : AddCircle L.val)-((v c : ℝ) : AddCircle L.val) := by
          simp only [f, AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul,
            AddCircle.coe_period, zsmul_zero, sub_zero]
        change dist (y c : AddCircle L.val) ((v c : ℝ) : AddCircle L.val) = |f y|
        rw [dist_eq_norm, ← heq]
        apply (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
        simpa only [abs_of_pos L.property] using hy.le
      exact ((chi_abs_smooth chi hc).comp hf).contDiffAt.congr_of_eventuallyEq he
    · have ha : 5/12 < coordinateDistance (.torus L) x (sitePoint v) c := by linarith
      have he : (fun y : Point => chi (coordinateDistance (.torus L) y (sitePoint v) c))
          =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [((coordinateDistance_lipschitz (.torus L) v c).continuous.tendsto x).eventually
          (lt_mem_nhds ha)] with y hy
        exact hc.2.2.2 _ (by
          rw [abs_of_nonneg (coordinateDistance_nonneg (.torus L) y _ c)]
          exact hy.le)
      exact contDiffAt_const.congr_of_eventuallyEq he

theorem centralRoot_smooth (g : Geometry) (hg : geometryValid g) (A : Finset Site)
    (chi : ℝ → ℝ) (hc : CentralBumpStatementV2 chi) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (centralRootV2 g A chi) := by
  apply ContDiff.sum
  intro v _
  exact contDiff_prod fun c _ => coordinateCutoff_smooth g hg chi hc v c

end SFLean.Full.W.ACAL25
