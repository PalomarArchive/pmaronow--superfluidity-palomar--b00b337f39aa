module

public import SFLean.W.DEDUP04.LocalVolume

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.DEDUP04
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.DEDUP04
open SFLean.Full.Thermal.Spatial SFLean.Full.W.THW036

def relevantLabels {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital) (X : Config j) : Finset (Fin j) :=
  Finset.univ.filter (fun i => ∃ y ∈ tsupport w.value, distance g (X i) y ≤ 2*r)

def nearCount {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital) (X : Config j) (y : Point) : ℝ :=
  ∑ i ∈ relevantLabels g r w X, (closeBox g r (X i)).indicator (fun _ => (1 : ℝ)) y

theorem nearCount_nonneg {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital) (X : Config j) (y : Point) :
    0 ≤ nearCount g r w X y :=
  Finset.sum_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => by norm_num) _)

theorem minimum_eq_one {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r)
    (X : Config j) (y : Point) (h : ∀ i, 2*r ≤ distance g y (X i)) :
    minimumCutoff g r X y = 1 := by
  apply le_antisymm (minimumCutoff_le_one g r X y)
  apply le_csInf (insert_nonempty _ _)
  rintro z (rfl | ⟨i, rfl⟩)
  · rfl
  · exact (insertionCutoff_eq_one hr (h i)).ge

theorem jointCutoff_gradient_zero {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r)
    (Y : Config (j+1)) (h : ∀ i : Fin j, 2*r < distance g (Y 0) (Y i.succ)) :
    gradientSq (jointCutoff g r j) Y = 0 := by
  have hnear : ∀ᶠ Z in nhds Y, ∀ i : Fin j, 2*r < distance g (Z 0) (Z i.succ) := by
    apply Filter.eventually_all.2
    intro i
    have hc : Continuous (fun Z : Config (j+1) => distance g (Z 0) (Z i.succ)) :=
      (continuous_distance g).comp
        ((show Continuous (fun Z : Config (j+1) => Z 0) from continuous_apply 0).prodMk
          (continuous_apply i.succ))
    have ho : IsOpen {Z : Config (j+1) | 2*r < distance g (Z 0) (Z i.succ)} :=
      isOpen_lt continuous_const hc
    exact ho.mem_nhds (h i)
  have he : jointCutoff g r j =ᶠ[nhds Y] fun _ => 1 := by
    filter_upwards [hnear] with Z hZ
    exact minimum_eq_one g hr (Fin.tail Z) (Z 0) (fun i => (hZ i).le)
  simp [gradientSq, he.fderiv_eq]

theorem head_gradient {j : ℕ} (w : Orbital) (hw : Differentiable ℝ w.value)
    (Y : Config (j+1)) :
    gradientSq (fun Z : Config (j+1) => w.value (Z 0)) Y = orbitalGradient w (Y 0) := by
  have he := (hw (Y 0)).hasFDerivAt.comp Y
    (ContinuousLinearMap.proj (0 : Fin (j+1)) : Config (j+1) →L[ℝ] Point).hasFDerivAt
  have hder := he.fderiv
  simp only [Function.comp_def, ContinuousLinearMap.proj_apply] at hder
  simp only [gradientSq, hder, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp [orbitalGradient]

theorem gradient_product_bound {j : ℕ} {f h : Config j → ℝ} (Y : Config j)
    (hf : DifferentiableAt ℝ f Y) (hh : DifferentiableAt ℝ h Y) :
    gradientSq (fun Z => f Z*h Z) Y ≤
      2*f Y^2*gradientSq h Y + 2*h Y^2*gradientSq f Y := by
  have hder := (hf.hasFDerivAt.mul hh.hasFDerivAt).fderiv
  simp only [Pi.mul_def] at hder
  simp only [gradientSq, hder, add_apply, smul_apply, smul_eq_mul,
    Real.norm_eq_abs, sq_abs, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  nlinarith [sq_nonneg (f Y * fderiv ℝ h Y (Pi.single p.1 (Pi.single p.2 1)) -
    h Y * fderiv ℝ f Y (Pi.single p.1 (Pi.single p.2 1)))]

theorem raw_gradient_pointwise {j : ℕ} (g : Geometry) {r : ℝ} (hr : 0 < r)
    (w : Orbital) (hw : orbitalValid g w) (X : Config j) (y : Point)
    (hd : DifferentiableAt ℝ (jointCutoff g r j) (Fin.cons y X)) :
    (∑ p : Direction (j+1), rawCoordinate g r w j p (Fin.cons y X)^2) ≤
      2*orbitalGradient w y + (288/r^2)*w.bound*nearCount g r w X y := by
  let Y : Config (j+1) := Fin.cons y X
  have hW : Differentiable ℝ w.value := hw.1.differentiable (by simp)
  have hh : DifferentiableAt ℝ (fun Z : Config (j+1) => w.value (Z 0)) Y :=
    (hW y).comp Y (differentiable_apply 0).differentiableAt
  have hp := gradient_product_bound Y hh hd
  have he : (fun Z : Config (j+1) => w.value (Z 0) * jointCutoff g r j Z) =
      rawInsertion g r w j := rfl
  rw [he, head_gradient w hW Y] at hp
  have hG : 0 ≤ orbitalGradient w y := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hC0 := minimumCutoff_nonneg g r X y
  have hC1 := minimumCutoff_le_one g r X y
  have hc : jointCutoff g r j Y^2 ≤ 1 := by
    change minimumCutoff g r X y^2 ≤ 1
    nlinarith
  have hcut : w.value y^2 * gradientSq (jointCutoff g r j) Y ≤
      w.bound*(12/r)^2*nearCount g r w X y := by
    by_cases hw0 : w.value y = 0
    · rw [hw0, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
      positivity [hw.2.2.2.2.1, nearCount_nonneg g r w X y]
    by_cases hclose : ∃ i : Fin j, distance g y (X i) ≤ 2*r
    · obtain ⟨i, hi⟩ := hclose
      have hcomm : distance g (X i) y = distance g y (X i) := by
        cases g with
        | torus L => simp [distance, OAI.HardSphere.torusDistance, dist_comm]
        | container U =>
          apply congrArg Real.sqrt
          apply Finset.sum_congr rfl
          intro c _
          ring
      have hmem : i ∈ relevantLabels g r w X :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, subset_tsupport w.value hw0, by rwa [hcomm]⟩
      have hn : 1 ≤ nearCount g r w X y := by
        have hsingle := Finset.single_le_sum
          (f := fun i => (closeBox g r (X i)).indicator (fun _ => (1 : ℝ)) y)
          (fun _ _ => Set.indicator_nonneg (fun _ _ => by norm_num) _) hmem
        rw [Set.indicator_of_mem (closeBox_contains g hr (X i) y hi)] at hsingle
        exact hsingle
      have hbound := jointCutoff_gradient_bound g hr j Y hd
      have hnonneg : 0 ≤ gradientSq (jointCutoff g r j) Y :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      calc
        _ ≤ w.bound*(12/r)^2 := mul_le_mul (hw.2.2.2.2.2.1 y) hbound hnonneg hw.2.2.2.2.1
        _ ≤ _ := le_mul_of_one_le_right (by positivity [hw.2.2.2.2.1]) hn
    · have hfar : ∀ i : Fin j, 2*r < distance g (Y 0) (Y i.succ) := by
        intro i
        exact lt_of_not_ge (fun h => hclose ⟨i,h⟩)
      rw [jointCutoff_gradient_zero g hr Y hfar, mul_zero]
      positivity [hw.2.2.2.2.1, nearCount_nonneg g r w X y]
  have hsum : (∑ p : Direction (j+1), rawCoordinate g r w j p (Fin.cons y X)^2) =
      gradientSq (rawInsertion g r w j) Y := by
    simp only [gradientSq, rawCoordinate, Real.norm_eq_abs, sq_abs, Y]
  rw [hsum]
  have hterm := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*orbitalGradient w y)
  have htwocut := mul_le_mul_of_nonneg_left hcut (by norm_num : (0:ℝ) ≤ 2)
  have heC : 2*(w.bound*(12/r)^2*nearCount g r w X y) =
      (288/r^2)*w.bound*nearCount g r w X y := by ring
  rw [heC] at htwocut
  change gradientSq (rawInsertion g r w j) Y ≤
    2*w.value y^2*gradientSq (jointCutoff g r j) Y +
      2*jointCutoff g r j Y^2*orbitalGradient w y at hp
  nlinarith

end SFLean.Full.W.DEDUP04
