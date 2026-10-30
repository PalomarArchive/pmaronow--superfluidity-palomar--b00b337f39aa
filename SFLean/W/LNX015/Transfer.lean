module

public import SFLean.W.LNX015.Trial
public import SFLean.W.LNX015.Donor
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/- Coordinate laws, diameters, and success events for Euclidean paths. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.W.LNX015
open SFLean.Full.NCRI

def toPoint (x : R3) : OAI.HardSphere.GaussianPacking.Point := WithLp.ofLp x
def toPointPath (p : Path) : C(Time, OAI.HardSphere.GaussianPacking.Point) :=
  ⟨fun u => toPoint (p u), by unfold toPoint; fun_prop⟩
def coordinates (p : Path) : OAI.HardSphere.PathCutoff.EuclideanPath :=
  fun c => ⟨fun u => p u c, by fun_prop⟩
def projectPath (L : Length) (p : Path) : OAI.HardSphere.ConfigurationPath 1 L :=
  OAI.HardSphere.Bridge.projectCurve L (toPointPath p)

lemma norm_toPoint_le (x : R3) : ‖toPoint x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro c
  exact PiLp.norm_apply_le x c

lemma square_toPoint_sub (x y : R3) :
    OAI.HardSphere.GaussianPacking.square (toPoint x - toPoint y) = dist x y ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  rfl

lemma projected_dist_le (L : Length) (x y : R3) :
    OAI.HardSphere.torusDistance L (OAI.HardSphere.Bridge.projectPoint L (toPoint x))
      (OAI.HardSphere.Bridge.projectPoint L (toPoint y)) ≤ dist x y := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) dist_nonneg).mp
  exact (OAI.HardSphere.Groups.projection_square_distance L (toPoint x) (toPoint y)).trans_eq
    (square_toPoint_sub x y)

lemma projected_dist_eq (L : Length) (x y : R3)
    (h : ∀ c, |x c-y c| ≤ L.val/2) :
    OAI.HardSphere.torusDistance L (OAI.HardSphere.Bridge.projectPoint L (toPoint x))
      (OAI.HardSphere.Bridge.projectPoint L (toPoint y)) = dist x y := by
  have he (c : Fin 3) : dist (x c : AddCircle L.val) (y c : AddCircle L.val) = dist (x c) (y c) := by
    have hh := (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
      (show |x c-y c| ≤ |L.val|/2 by simpa [abs_of_pos L.property] using h c)
    simpa only [AddCircle.coe_sub, dist_eq_norm, Real.norm_eq_abs] using hh
  rw [OAI.HardSphere.torusDistance, EuclideanSpace.dist_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [show dist (OAI.HardSphere.Bridge.projectPoint L (toPoint x) c)
    (OAI.HardSphere.Bridge.projectPoint L (toPoint y) c) = dist (x c) (y c) from he c]

lemma interval_mem (a b u : Time) (hab : a ≤ b) :
    OAI.HardSphere.PathCutoff.intervalTime a b u ∈ Icc a b := by
  constructor <;> change _ ≤ _
  · change a.val ≤ (1-u.val)*a.val+u.val*b.val
    nlinarith [u.property.1, show a.val ≤ b.val from hab]
  · change (1-u.val)*a.val+u.val*b.val ≤ b.val
    nlinarith [u.property.2, show a.val ≤ b.val from hab]

lemma interval_representation (a b s : Time) (hab : a ≤ b) (hs : s ∈ Icc a b) :
    ∃ u : Time, OAI.HardSphere.PathCutoff.intervalTime a b u = s := by
  rcases hab.eq_or_lt with he | he
  · have hsa : s = a := le_antisymm (he ▸ hs.2) hs.1
    exact ⟨0, by simpa only [hsa] using OAI.HardSphere.PathCutoff.intervalTime_zero a b⟩
  · have hp : 0 < b.val-a.val := sub_pos.mpr he
    let u : Time := ⟨(s.val-a.val)/(b.val-a.val),
      div_nonneg (sub_nonneg.mpr hs.1) hp.le,
      (div_le_one hp).mpr (by have hb : s.val ≤ b.val := hs.2; linarith)⟩
    refine ⟨u, Subtype.ext ?_⟩
    change (1-(s.val-a.val)/(b.val-a.val))*a.val+
      (s.val-a.val)/(b.val-a.val)*b.val = s.val
    field_simp
    ring

lemma diameter_eq_lifted (a b : Time) (hab : a ≤ b) (p : Path) :
    diameter a b p = OAI.HardSphere.PathCutoff.liftedDiameter a b (coordinates p) := by
  have hd (s q : Time) :
      dist (p (OAI.HardSphere.PathCutoff.intervalTime a b s))
        (p (OAI.HardSphere.PathCutoff.intervalTime a b q)) =
        OAI.HardSphere.PathCutoff.liftedDiameterMap a b (coordinates p) (s,q) := by
    simp [EuclideanSpace.dist_eq, Real.dist_eq, OAI.HardSphere.PathCutoff.liftedDiameterMap,
      coordinates]
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (norm_nonneg _)
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨s, rfl⟩ := interval_representation a b u hab hu
    obtain ⟨q, rfl⟩ := interval_representation a b v hab hv
    rw [hd]
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm
      (OAI.HardSphere.PathCutoff.liftedDiameterMap a b (coordinates p)) (s,q)
  · apply (ContinuousMap.norm_le _ Metric.diam_nonneg).mpr
    intro sq
    change |OAI.HardSphere.PathCutoff.liftedDiameterMap a b (coordinates p) sq| ≤ _
    rw [←hd sq.1 sq.2, abs_of_nonneg dist_nonneg]
    exact Metric.dist_le_diam_of_mem (isCompact_Icc.image p.continuous).isBounded
      (mem_image_of_mem p (interval_mem a b sq.1 hab))
      (mem_image_of_mem p (interval_mem a b sq.2 hab))

lemma projected_diameter_le (L : Length) (a b : Time) (hab : a ≤ b) (p : Path) :
    OAI.HardSphere.PathCutoff.intervalDiameter a b (projectPath L p) ≤ diameter a b p := by
  rw [diameter_eq_lifted a b hab p]
  exact OAI.HardSphere.PathCutoff.intervalDiameter_le_lifted
    (OAI.HardSphere.Bridge.projectCurve_lift L (toPointPath p)) a b

lemma regular_iff_projected (s : Spatial) (D α t : ℝ) (L : Length)
    (hm : 0 < meshCount D α t) (hr : 0 < α/D)
    (hR : D^(1/12 : ℝ)*(α/D) < L.val/2) (hS : closeScale s D/8 < L.val/2) (p : Path) :
    regular s D α t p ↔
      OAI.HardSphere.PathCutoff.Regular (meshCount D α t) (α/D) (D^(1/12 : ℝ)) s.Creg
        (clampTime (D⁻¹/(2*t))) (closeScale s D/8) (projectPath L p) := by
  have hq : (0 : ℝ) < meshCount D α t := by exact_mod_cast hm
  let u := clampTime (D⁻¹/(2*t))
  rw [projectPath, OAI.HardSphere.PathCutoff.regular_lifted_iff
    (OAI.HardSphere.Bridge.projectCurve_lift L (toPointPath p)) _ hr hR hS]
  change regular s D α t p ↔
    ((∀ j : Fin (meshCount D α t),
      OAI.HardSphere.PathCutoff.liftedDiameter 0 1 (coordinates (meshPath j p))/(α/D) ≤ _) ∧
     (∑ j : Fin (meshCount D α t),
      (1+OAI.HardSphere.PathCutoff.liftedDiameter 0 1 (coordinates (meshPath j p))/(α/D))^3) ≤
      s.Creg*(meshCount D α t : ℝ)) ∧
    (OAI.HardSphere.PathCutoff.liftedDiameter 0 u (coordinates p) ≤ closeScale s D/8 ∧
     OAI.HardSphere.PathCutoff.liftedDiameter (reverseTime u) 1 (coordinates p) ≤ closeScale s D/8)
  simp only [←diameter_eq_lifted 0 1 zero_le_one,
    ←diameter_eq_lifted 0 u u.property.1,
    ←diameter_eq_lifted (reverseTime u) 1 (reverseTime u).property.2]
  unfold regular
  rw [←div_eq_inv_mul, div_le_iff₀ hq]
  tauto

lemma toPointPath_continuous : Continuous toPointPath := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path × Time => toPoint (p.1 p.2))
  unfold toPoint
  fun_prop

lemma noise3_eq : noise3 = OAI.HardSphere.Bridge.law := by
  rw [noise3, SFLean.Full.Defs.Paths.OAIBridge.bridge_correspondence.2]
  rfl

lemma leb_map_toPoint : leb.map toPoint = pointLebesgue := by
  rw [leb, SFLean.Full.Defs.Paths.euclideanLebesgue,
    (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume]
  exact (PiLp.volume_preserving_ofLp (Fin 3)).map_eq

lemma toPointPath_trialPath (t : ℝ) (y z u : R3) (w : Noise3 × Noise3) :
    toPointPath (trialPath t y z u w) =
      OAI.HardSphere.Bridge.trialPath t (toPoint y) (toPoint z) (toPoint u) w := by
  ext a c
  simp [toPointPath, toPoint, trialPath, leg, pin, leftTime, rightTime, reverseTime,
    SFLean.Full.Defs.Paths.timeMap, OAI.HardSphere.Bridge.trialPath, OAI.HardSphere.Bridge.leg,
    OAI.HardSphere.Bridge.mean, OAI.HardSphere.Bridge.pinned, OAI.HardSphere.Bridge.center,
    OAI.HardSphere.Bridge.leftTime, OAI.HardSphere.Bridge.rightTime,
    OAI.HardSphere.Wiener.reverseTime, OAI.HardSphere.Wiener.linearPath]

lemma trial_map_toPoint (t : ℝ) (y z u : R3) :
    (trial t y z u).map toPointPath =
      OAI.HardSphere.Bridge.trialKernel t (toPoint y) (toPoint z) (toPoint u) := by
  have hp : Measurable (trialPath t y z u) :=
    ((trialPath_continuous t y z).comp (continuous_const.prodMk continuous_id)).measurable
  rw [OAI.HardSphere.Bridge.trialKernel_apply, ←noise3_eq, trial,
    Measure.map_map toPointPath_continuous.measurable hp]
  congr 1

lemma donor_success_subset (s : Spatial) (D α t : ℝ) (L : Length) (hL : 50 < L.val)
    (hm : 0 < meshCount D α t) (hr : 0 < α/D)
    (hR : D^(1/12 : ℝ)*(α/D) < L.val/2) (hS : closeScale s D/8 < L.val/2)
    (w : Time) (hw : OAI.HardSphere.Wiener.prefixTime OAI.HardSphere.Bridge.midpointTime w =
      clampTime (D⁻¹/(2*t)))
    {N : ℕ} (v : Cell) (x : ConfigurationPath N) (i : Fin N) :
    toPointPath ⁻¹' OAI.HardSphere.Bridge.SuccessExcept ⌈t/(α/D)^2⌉₊ (α/D)
      (D^(1/12 : ℝ)) s.Creg (closeScale s D/8) w (toPoint (center v))
      (fun j => projectPath L (particle x j)) i ⊆ successful s D α t v x i := by
  intro p hp
  rcases hp with ⟨⟨hreg, hconf⟩, hno⟩
  refine ⟨⟨(regular_iff_projected s D α t L hm hr hR hS p).mpr ?_, ?_⟩, ?_⟩
  · simpa only [meshCount, two_mul, hw, projectPath] using hreg
  · intro u
    have hb (c : Fin 3) : |p u c - center v c| ≤ L.val/2 := by
      have h10 := (norm_le_pi_norm (toPoint (p u)-toPoint (center v)) c).trans (hconf u).1
      change |p u c - center v c| ≤ 10 at h10
      linarith
    rw [←projected_dist_eq L (p u) (center v) hb]
    exact (hconf u).2
  · intro j hji hpj
    obtain ⟨u, hu⟩ := hpj
    apply hno j hji
    exact ⟨u, (projected_dist_le L (p u) (x u j)).trans hu⟩

end SFLean.Full.W.LNX015
