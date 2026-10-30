module

public import SFLean.W.F2TA001.Metric
public import SFLean.Full.Fix2.THM1.Close

@[expose] public section

noncomputable section
open Classical Set
open scoped BigOperators NNReal

namespace SFLean.Full.W.F2TA001
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial OAI.HardSphere

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

lemma euclidean_near_motion (X Y : ι → EuclideanSpace ℝ (Fin 3)) :
    (∑ i, (nearRadius Y i - nearRadius X i)^2) ≤ 502 * ∑ i, dist (X i) (Y i)^2 := by
  apply near_motion
  intro Z hZ k
  suffices h : (Finset.univ.filter (fun i => nearLabel Z i = k)).card ≤
      5 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) by simpa using h
  apply nearest_incoming_card _ (fun i => Z i - Z k)
  · intro i hi hz
    have hik : i ≠ k := by
      intro he
      exact nearLabel_ne Z i ((Finset.mem_filter.mp hi).2.trans he.symm)
    exact hik (hZ (sub_eq_zero.mp hz))
  · intro i hi l _ hil
    have h := nearRadius_le Z i l hil.symm
    have he := (Finset.mem_filter.mp hi).2
    simpa only [nearRadius, he, dist_eq_norm, sub_sub_sub_cancel_right] using h

lemma torus_nearRadius (L : Length) (X : ι → EuclideanTorus L) (i : ι) :
    nearRadius X i = nearestParticleDistance L (fun k => WithLp.ofLp (X k)) i := by
  apply le_antisymm
  · have h := nearRadius_le X i
      (nearestLabel L (fun k => WithLp.ofLp (X k)) i) (nearestLabel_ne L _ i)
    simpa only [← euclideanTorusPoint_dist, euclideanTorusPoint, WithLp.toLp_ofLp,
      nearestParticleDistance] using h
  · simpa only [← euclideanTorusPoint_dist, euclideanTorusPoint, WithLp.toLp_ofLp,
      nearRadius] using nearestParticleDistance_le L (fun k => WithLp.ofLp (X k)) i
      (nearLabel X i) (nearLabel_ne X i)

lemma torus_near_motion (L : Length) (X Y : ι → EuclideanTorus L) :
    (∑ i, (nearRadius Y i - nearRadius X i)^2) ≤ 502 * ∑ i, dist (X i) (Y i)^2 := by
  simpa only [torus_nearRadius, ← euclideanTorusPoint_dist, euclideanTorusPoint,
    WithLp.toLp_ofLp] using nearestParticleDistance_sum_sq_all L
    (fun k => WithLp.ofLp (X k)) (fun k => WithLp.ofLp (Y k))

lemma container_distance (U : Set Point) (x y : Point) :
    distance (.container U) x y = dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 y) := by
  simp [distance, dist_eq_norm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

lemma distanceTo_infDist {E : Type*} [MetricSpace E] (g : Geometry)
    (f : Point → E) (hf : ∀ x y, distance g x y = dist (f x) (f y))
    (A : Finset Site) (hA : A.Nonempty) (x : Point) :
    distanceTo g A x = Metric.infDist (f x) ((fun v => f (sitePoint v)) '' (A : Set Site)) := by
  let S := (fun v => f (sitePoint v)) '' (A : Set Site)
  have hs : S.Nonempty := hA.to_set.image _
  have he : {d | ∃ v ∈ A, d = distance g x (sitePoint v)} =
      (fun y => dist (f x) y) '' S := by
    ext d
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨f (sitePoint v), ⟨v, hv, rfl⟩, (hf _ _).symm⟩
    · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, (hf _ _).symm⟩
  rw [distanceTo, if_neg hA.ne_empty, he]
  exact (Metric.isGLB_infDist hs).csInf_eq (hs.image _)

lemma nearestFactor_radius {E : Type*} [MetricSpace E] {j : ℕ} [Nontrivial (Fin j)]
    (g : Geometry) (f : Point → E) (hf : ∀ x y, distance g x y = dist (f x) (f y))
    {s : ℝ} (hs : 0 < s) (X : Config j) (i : Fin j) :
    nearestFactor g s X i = closeRamp (2 - nearRadius (fun k => f (X k)) i / s)^2 := by
  let Z : Fin j → E := fun k => f (X k)
  have hb : BddAbove (insert 0 (Set.range (fun k : {k : Fin j // k ≠ i} =>
      neighborCutoff (distance g (X i) (X k.val) / s)))) := by
    refine ⟨1, ?_⟩
    rintro z (rfl | ⟨k, rfl⟩)
    · norm_num
    · change closeRamp (2 - distance g (X i) (X k.val) / s)^2 ≤ 1
      have h₁ := closeRamp_nonneg (2 - distance g (X i) (X k.val) / s)
      have h₂ := closeRamp_le_one (2 - distance g (X i) (X k.val) / s)
      nlinarith only [h₁, h₂]
  apply le_antisymm
  · apply csSup_le (Set.insert_nonempty _ _)
    rintro z (rfl | ⟨k, rfl⟩)
    · exact sq_nonneg _
    · change closeRamp (2 - distance g (X i) (X k.val) / s)^2 ≤ _
      have hd := div_le_div_of_nonneg_right (nearRadius_le Z i k.val k.property) hs.le
      rw [hf]
      change nearRadius (fun k => f (X k)) i / s ≤ dist (f (X i)) (f (X k.val)) / s at hd
      apply pow_le_pow_left₀ (closeRamp_nonneg _)
      exact max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_left hd 2))
  · apply le_csSup hb
    exact Set.mem_insert_of_mem _ ⟨⟨nearLabel Z i, nearLabel_ne Z i⟩, by
      change closeRamp (2 - distance g (X i) (X (nearLabel Z i)) / s)^2 = _
      rw [hf]
      rfl⟩

lemma closeEnlargement_profile {E : Type*} [MetricSpace E] {j : ℕ} [Nontrivial (Fin j)]
    (g : Geometry) (f : Point → E) (hf : ∀ x y, distance g x y = dist (f x) (f y))
    (A : Finset Site) (hA : A.Nonempty) {s : ℝ} (hs : 0 < s) (X : Config j) :
    closeEnlargement g A s X =
      rootProfile ((fun v => f (sitePoint v)) '' (A : Set Site)) s (fun k => f (X k))^2 := by
  rw [closeEnlargement, if_neg hA.ne_empty, rootProfile_sq]
  apply Finset.sum_congr rfl
  intro i _
  rw [nearestFactor_radius g f hf hs, distanceTo_infDist g f hf A hA]
  simp only [spatialCutoff, amplitude, closeRamp, mul_pow]

def torusPoint (L : Length) (x : Point) : EuclideanTorus L :=
  euclideanTorusPoint L (fun c => (x c : AddCircle L.val))

lemma torusPoint_distance (L : Length) (x y : Point) :
    distance (.torus L) x y = dist (torusPoint L x) (torusPoint L y) :=
  (euclideanTorusPoint_dist L _ _).symm

def closeRoot {j : ℕ} [Nontrivial (Fin j)] (g : Geometry) (A : Finset Site)
    (s : ℝ) (X : Config j) : ℝ :=
  match g with
  | .torus L => rootProfile ((fun v => torusPoint L (sitePoint v)) '' (A : Set Site)) s
      (fun i => torusPoint L (X i))
  | .container _ => rootProfile
      ((fun v => (WithLp.toLp 2 (sitePoint v) : EuclideanSpace ℝ (Fin 3))) '' (A : Set Site)) s
      (fun i => WithLp.toLp 2 (X i))

lemma closeRoot_sq {j : ℕ} [Nontrivial (Fin j)] (g : Geometry)
    (A : Finset Site) (hA : A.Nonempty) {s : ℝ} (hs : 0 < s) (X : Config j) :
    closeRoot g A s X ^ 2 = closeEnlargement g A s X := by
  cases g with
  | torus L => exact (closeEnlargement_profile _ _ (torusPoint_distance L) A hA hs X).symm
  | container U => exact (closeEnlargement_profile _ _ (container_distance U) A hA hs X).symm

lemma closeRoot_nonneg {j : ℕ} [Nontrivial (Fin j)] (g : Geometry)
    (A : Finset Site) (s : ℝ) (X : Config j) : 0 ≤ closeRoot g A s X := by
  cases g <;> exact norm_nonneg _

lemma closeRoot_sq_le {j : ℕ} [Nontrivial (Fin j)] (g : Geometry)
    (A : Finset Site) (s : ℝ) (X : Config j) : closeRoot g A s X ^ 2 ≤ j := by
  cases g <;> exact (rootProfile_sq_le _ _ _).trans_eq (by simp)

lemma closeRoot_symmetric {j : ℕ} [Nontrivial (Fin j)] (g : Geometry)
    (A : Finset Site) (s : ℝ) : symmetricReal j (closeRoot g A s) := by
  intro π X
  cases g with
  | torus L =>
    exact rootProfile_permute π
      ((fun v => torusPoint L (sitePoint v)) '' (A : Set Site)) s (fun i => torusPoint L (X i))
  | container U =>
    exact rootProfile_permute π
      ((fun v => (WithLp.toLp 2 (sitePoint v) : EuclideanSpace ℝ (Fin 3))) '' (A : Set Site)) s
      (fun i => WithLp.toLp 2 (X i))

lemma torusPoint_shift (L : Length) (x : Point) (z : Fin 3 → ℤ) :
    torusPoint L (fun c => x c + L.val * (z c : ℝ)) = torusPoint L x := by
  unfold torusPoint euclideanTorusPoint
  congr 1
  funext c
  change ((x c + L.val * (z c : ℝ) : ℝ) : AddCircle L.val) = (x c : AddCircle L.val)
  rw [mul_comm L.val, ← zsmul_eq_mul, AddCircle.coe_add, AddCircle.coe_zsmul,
    AddCircle.coe_period, zsmul_zero, add_zero]

lemma closeRoot_periodic {j : ℕ} [Nontrivial (Fin j)] (g : Geometry)
    (A : Finset Site) (s : ℝ) : periodicReal g j (closeRoot g A s) := by
  cases g with
  | container U => trivial
  | torus L =>
    intro z X
    change (rootProfile _ s (fun i => torusPoint L
      (fun c => X i c + L.val * (z i c : ℝ))) : ℂ) = _
    simp only [torusPoint_shift]
    rfl

lemma closeRoot_motion {j : ℕ} [Nontrivial (Fin j)] (g : Geometry)
    (A : Finset Site) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (X Y : Config j) :
    |closeRoot g A s Y - closeRoot g A s X| ≤
      (32/s) * Real.sqrt (∑ i, distance g (X i) (Y i)^2) := by
  cases g with
  | torus L =>
    simpa only [closeRoot, torusPoint_distance] using
      rootProfile_motion (torus_near_motion L)
        ((fun v => torusPoint L (sitePoint v)) '' (A : Set Site)) hs hs1
        (fun i => torusPoint L (X i)) (fun i => torusPoint L (Y i))
  | container U =>
    simpa only [closeRoot, container_distance] using
      rootProfile_motion euclidean_near_motion
        ((fun v => (WithLp.toLp 2 (sitePoint v) : EuclideanSpace ℝ (Fin 3))) '' (A : Set Site)) hs hs1
        (fun i => (WithLp.toLp 2 (X i) : EuclideanSpace ℝ (Fin 3)))
        (fun i => WithLp.toLp 2 (Y i))

lemma distance_le_euclidean (g : Geometry) (x y : Point) :
    distance g x y ≤ dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 y) := by
  cases g with
  | container U => exact le_of_eq (container_distance U x y)
  | torus L =>
    rw [distance, torusDistance, dist_eq_norm, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro c _
    apply pow_le_pow_left₀ dist_nonneg
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm

end SFLean.Full.W.F2TA001
