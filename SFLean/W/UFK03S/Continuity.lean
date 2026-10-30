module

public import SFLean.W.UFK03S.PrefixLaw

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK03S

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA05
open SFLean.Full.Contrib.UFK SFLean.Full.Contrib.UFK03S
open SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def returnFromPaths (G : Set (Euclidean ι)) :
    Lp ℂ 2 (sampleLaw ι) →L[ℂ] Operators.physicalSpace (euclideanFormDomain ι G) :=
  (Operators.physicalSpace (euclideanFormDomain ι G)).subtypeL.adjoint.comp
    (pullStart (ι := ι)).toContinuousLinearMap.adjoint

theorem returnFromPaths_pair (G : Set (Euclidean ι))
    (g : Operators.physicalSpace (euclideanFormDomain ι G))
    (v : Lp ℂ 2 (sampleLaw ι)) :
    inner ℂ g (returnFromPaths G v) = inner ℂ (pullStart (g : EuclideanL2 ι)) v := by
  rw [returnFromPaths, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem returnFromPaths_start (G : Set (Euclidean ι))
    (g : Operators.physicalSpace (euclideanFormDomain ι G)) :
    returnFromPaths G (pullStart (g : EuclideanL2 ι)) = g := by
  apply ext_inner_left ℂ
  intro h
  rw [returnFromPaths_pair, LinearIsometry.inner_map_map]
  rfl

theorem represented_eq_wiener (hW : EuclideanZeroWienerPairingStatement)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (hb : Bornology.IsBounded G)
    (P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι G))
    (hP : KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G)
      (euclideanKernel ι (fun _ => 1) G (fun _ => 0)) P)
    (t : ℝ) (ht : 0 < t) (g : Operators.physicalSpace (euclideanFormDomain ι G)) :
    P t g = returnFromPaths G (survivalMultiplier G hG t (pullEnd t (g : EuclideanL2 ι))) := by
  apply ext_inner_left ℂ
  intro f
  rw [returnFromPaths_pair, (hP t ht g f).2]
  exact hW ι G hG hb t ht g f (hP t ht g f).1

def clippedTime (r : ℝ) : Time :=
  ⟨min 1 (max 0 r), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem clippedTime_continuous : Continuous clippedTime := by
  fun_prop [clippedTime]

theorem clippedTime_val (r : ℝ) (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    (clippedTime r).val = r := by simp [clippedTime, h₀, h₁]

theorem represented_continuousAt_pos (hW : EuclideanZeroWienerPairingStatement)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (hb : Bornology.IsBounded G)
    (P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι G))
    (hP : KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G)
      (euclideanKernel ι (fun _ => 1) G (fun _ => 0)) P)
    (g : Operators.physicalSpace (euclideanFormDomain ι G))
    (t : ℝ) (ht : 0 < t) : ContinuousAt (fun s => P s g) t := by
  let T := 2 * t
  have hT : 0 < T := by dsimp [T]; positivity
  let u (s : ℝ) := clippedTime (s / T)
  have hu : Continuous u := clippedTime_continuous.comp (continuous_id.div_const T)
  have hc : Continuous (fun s : ℝ => returnFromPaths G
      (prefixMultiplier G hG T (u s) (pullAt T (u s) (g : EuclideanL2 ι)))) :=
    (returnFromPaths G).continuous.comp ((prefixKilledPull_continuous G hG T g).comp hu)
  have he : (fun s => P s g) =ᶠ[𝓝 t] (fun s => returnFromPaths G
      (prefixMultiplier G hG T (u s) (pullAt T (u s) (g : EuclideanL2 ι)))) := by
    have htT : t < T := by dsimp [T]; linarith
    filter_upwards [Ioo_mem_nhds ht htT] with s hs
    have hus : (u s).val = s / T :=
      clippedTime_val _ (div_nonneg hs.1.le hT.le) ((div_le_one hT).mpr hs.2.le)
    have hTu : T * (u s).val = s := by rw [hus]; field_simp
    rw [represented_eq_wiener hW G hG hb P hP s hs.1]
    apply ext_inner_left ℂ
    intro f
    rw [returnFromPaths_pair, returnFromPaths_pair]
    simpa only [hTu] using killed_inner_eq_prefix G hG T hT.le (u s)
      (g : EuclideanL2 ι) (f : EuclideanL2 ι)
  exact hc.continuousAt.congr he.symm

theorem represented_continuousAt_zero (hW : EuclideanZeroWienerPairingStatement)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (hb : Bornology.IsBounded G)
    (P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι G))
    (hP : KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G)
      (euclideanKernel ι (fun _ => 1) G (fun _ => 0)) P)
    (hz : ∀ t, t ≤ 0 → P t = 1)
    (g : Operators.physicalSpace (euclideanFormDomain ι G)) :
    ContinuousAt (fun t => P t g) 0 := by
  have h := (returnFromPaths G).continuous.continuousAt.tendsto.comp
    (killedPull_tendsto_zero G hG g)
  rw [returnFromPaths_start] at h
  have hi := h.if' (tendsto_const_nhds (x := g)) (p := fun t => 0 < t)
  have he (t : ℝ) : (if 0 < t then returnFromPaths G
      (survivalMultiplier G hG t (pullEnd t (g : EuclideanL2 ι))) else g) = P t g := by
    by_cases ht : 0 < t
    · rw [if_pos ht, represented_eq_wiener hW G hG hb P hP t ht]
    · rw [if_neg ht, hz t (le_of_not_gt ht), one_apply_eq_self]
  change Tendsto _ _ _
  simpa only [Function.comp_def, he, hz 0 le_rfl, one_apply_eq_self] using hi

theorem EuclideanZeroContinuityStatement_of_wiener
    (hW : EuclideanZeroWienerPairingStatement) : EuclideanZeroContinuityStatement := by
  intro ι _ _ G hG hb P hP hz g
  have hc : Continuous (fun t : ℝ => P t g) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have he : (fun _ : ℝ => g) =ᶠ[𝓝 t] (fun s => P s g) := by
        filter_upwards [gt_mem_nhds ht] with s hs
        rw [hz s hs.le, one_apply_eq_self]
      exact continuousAt_const.congr he
    · exact represented_continuousAt_zero hW G hG hb P hP hz g
    · exact represented_continuousAt_pos hW G hG hb P hP g t ht
  exact hc.comp (continuous_const.max continuous_id)

end SFLean.Full.W.UFK03S
