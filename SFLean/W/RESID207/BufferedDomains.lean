module

public import SFLean.W.RESID207.PointProduct

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ContDiff BigOperators

namespace SFLean.Full.W.RESID207
open Thermal.Energy Thermal.Spatial

theorem allCoordinates_closed (n : ℕ) {S : Set Point} (hS : IsClosed S) :
    IsClosed {X : Config n | ∀ i, X i ∈ S} := by
  have he : {X : Config n | ∀ i, X i ∈ S} = ⋂ i : Fin n, (fun X : Config n => X i) ⁻¹' S := by
    ext X; simp
  rw [he]
  exact isClosed_iInter fun i => hS.preimage (continuous_apply i)

theorem allCoordinates_open (n : ℕ) {S : Set Point} (hS : IsOpen S) :
    IsOpen {X : Config n | ∀ i, X i ∈ S} := by
  have he : {X : Config n | ∀ i, X i ∈ S} = ⋂ i : Fin n, (fun X : Config n => X i) ⁻¹' S := by
    ext X; simp
  rw [he]
  exact isOpen_iInter_of_finite fun i => hS.preimage (continuous_apply i)

theorem inside_restriction (g : Geometry) (r : ℝ) (n : ℕ) (A : Finset Site)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {u : Jet g n}
    (hu : u ∈ formDomain g r n univ false)
    (hs : ∀ᵐ X ∂configLaw g n, u.1 X ≠ 0 → ∀ i, X i ∈ ACAL28.closedCentral g A a) :
    u ∈ formDomain g r n (centralRegion g A b) false := by
  let c : ℝ := (a+b)/2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  obtain ⟨m, hms, hmp, ⟨K, hmL⟩, hmb, hm1, hmt⟩ :=
    smoothCentralCutoff g A (ha.trans hac.le) hcb
  let S := {X : Config n | ∀ i, X i ∈ ACAL28.closedCentral g A a}
  let T := {X : Config n | ∀ i, X i ∈ centralRegion g A c}
  have hS : IsClosed S := allCoordinates_closed n (ACAL28.closedCentral_isClosed g A a)
  have hT : IsOpen T := allCoordinates_open n (ACAL28.centralRegion_isOpen g A c)
  have hST : S ⊆ T := fun X hX i => ACAL28.closedCentral_subset_centralRegion g A hac (hX i)
  have hOne : ∀ X ∈ T, pointProduct n m X = 1 := by
    intro X hX
    have he : ∏ i, m (X i) = 1 := Finset.prod_eq_one fun i _ =>
      hm1 (X i) (ACAL28.centralRegion_subset_closedCentral g A c (hX i))
    simp only [pointProduct, he, Complex.ofReal_one]
  apply restrict_domain hS (pointProduct_smooth n hms) (pointProduct_periodic g n hmp)
    (pointProduct_memLp g n hms hmb) (pointProduct_derivative_memLp g n hms hmL hmb)
    (fun X hX i => hmt (pointProduct_support n m hX i))
    (fun X hX => hOne X (hST hX)) ?_ hu hs
  intro p X hX
  exact derivative_zero_of_eq_one hT hOne (hST hX) p

theorem outside_restriction (g : Geometry) (r : ℝ) (n : ℕ) (A : Finset Site)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {u : Jet g n}
    (hu : u ∈ formDomain g r n univ false)
    (hs : ∀ᵐ X ∂configLaw g n, u.1 X ≠ 0 → ∀ i, X i ∉ centralRegion g A b) :
    u ∈ formDomain g r n (ACAL28.closedCentral g A a)ᶜ false := by
  let c : ℝ := (a+b)/2
  let d : ℝ := (c+b)/2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hcd : c < d := by dsimp [d]; linarith
  have hdb : d < b := by dsimp [d]; linarith
  obtain ⟨m, hms, hmp, ⟨K, hmL⟩, hmb, hm1, hmt⟩ :=
    smoothCentralCutoff g A (ha.trans hac.le) hcd
  let q : Point → ℝ := fun x => 1 - m x
  have hqs : ContDiff ℝ ∞ q := contDiff_const.sub hms
  have hqp : pointPeriodic g q := by
    cases g with
    | container U => trivial
    | torus L => exact fun z x => congrArg (1 - ·) (hmp z x)
  have hqL : LipschitzWith K q := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [q, dist_sub_left] using hmL.dist_le_mul x y
  have hqb : ∀ x, q x ∈ Icc 0 1 := fun x =>
    ⟨sub_nonneg.mpr (hmb x).2, sub_le_self _ (hmb x).1⟩
  have hqt : tsupport q ⊆ (centralRegion g A c)ᶜ := by
    apply closure_minimal ?_ (ACAL28.centralRegion_isOpen g A c).isClosed_compl
    intro x hx hin
    exact hx (by dsimp [q]; rw [hm1 x (ACAL28.centralRegion_subset_closedCentral g A c hin)]; ring)
  let S := {X : Config n | ∀ i, X i ∉ centralRegion g A b}
  let T := {X : Config n | ∀ i, X i ∉ ACAL28.closedCentral g A d}
  have hS : IsClosed S := allCoordinates_closed n (ACAL28.centralRegion_isOpen g A b).isClosed_compl
  have hT : IsOpen T := allCoordinates_open n (ACAL28.closedCentral_isClosed g A d).isOpen_compl
  have hST : S ⊆ T := fun X hX i hin =>
    hX i (ACAL28.closedCentral_subset_centralRegion g A hdb hin)
  have hOne : ∀ X ∈ T, pointProduct n q X = 1 := by
    intro X hX
    have he : ∏ i, q (X i) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      have hmzero : m (X i) = 0 := image_eq_zero_of_notMem_tsupport (fun hi =>
        hX i (ACAL28.centralRegion_subset_closedCentral g A d (hmt hi)))
      simp only [q, hmzero, sub_zero]
    simp only [pointProduct, he, Complex.ofReal_one]
  apply restrict_domain hS (pointProduct_smooth n hqs) (pointProduct_periodic g n hqp)
    (pointProduct_memLp g n hqs hqb) (pointProduct_derivative_memLp g n hqs hqL hqb)
    ?_ (fun X hX => hOne X (hST hX)) ?_ hu hs
  · intro X hX i hin
    exact hqt (pointProduct_support n q hX i)
      (ACAL28.closedCentral_subset_centralRegion g A hac hin)
  · intro p X hX
    exact derivative_zero_of_eq_one hT hOne (hST hX) p

end SFLean.Full.W.RESID207
