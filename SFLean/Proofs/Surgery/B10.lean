module

public import SFLean.Proofs.Surgery.B10_Marginal

@[expose] public section

/-!
# Lemma 7.8, consequence (7.10)
Source: `06-surgery.tex`, lines 371–379, frozen at `edaf382`.
Approach: split over the union of selected rows and reindex the source quadruple.
The second rate retains the conjugated permutation in the frozen contract.
-/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

namespace B10

theorem selected_fixed {G : CellGeom Cell} {D : RowData I J Cell Grp} {a : Grp}
    (u : LabeledRoute G D a) (i : I) (hi : i ∉ u.selected) : u.perm i = i := by
  apply List.formPerm_apply_of_notMem
  simpa only [LabeledRoute.selected, Labeling.selected, List.mem_toFinset] using hi

theorem source_of_rate {G : CellGeom Cell} {D : RowData I J Cell Grp}
    {RM : RouteMap G Skel} {a : Grp} (u : LabeledRoute G D a) (τ : I ≃ J)
    (Γ : Skel) (h : u.R RM τ Γ ≠ 0) : ∀ i ∈ u.selected, D.A i (τ i) = true := by
  have hr : rate u.2 τ ≠ 0 := by
    intro hz
    apply h
    simp [LabeledRoute.R, selRate, hz]
  intro i hi
  obtain ⟨k, rfl⟩ := (show ∃ k : Fin u.1.toRoute.cells.length, (u.2 k).1 = i by
    simpa only [LabeledRoute.selected, Labeling.selected, Labeling.rows,
      List.mem_toFinset, List.mem_ofFn] using hi)
  by_contra ha
  apply hr
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  simp [ha]

theorem composed_off {G : CellGeom Cell} {D : RowData I J Cell Grp} {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (σ : I ≃ J)
    (i : I) (hi : i ∈ (u.selected ∪ v.selected)ᶜ) :
    ract σ (u.perm⁻¹ * v.perm⁻¹) i = σ i := by
  have hu : u.perm⁻¹ i = i := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (selected_fixed u i (fun h => (Finset.mem_compl.mp hi) (Finset.mem_union_left _ h))).symm
  have hv : v.perm⁻¹ i = i := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (selected_fixed v i (fun h => (Finset.mem_compl.mp hi) (Finset.mem_union_right _ h))).symm
  simp [ract, Equiv.Perm.mul_apply, hu, hv]

theorem measurable_incoming {G : CellGeom Cell} {D : RowData I J Cell Grp}
    (F : Fiber I J P) (hF : FiberLaws F) (RM : RouteMap G Skel)
    {a : Grp} (u : LabeledRoute G D a) (Γ : Skel) (τ : I ≃ J) :
    Measurable (incoming D F RM u Γ τ) := by
  unfold incoming Fiber.cDens
  simp only [div_eq_mul_inv]
  exact (measurable_const.mul (measurable_ZS F hF _ _)).mul
    (measurable_ZS F hF _ _).inv

theorem conditional_to_partition (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData)
    (hfour : FourIntegralStatement G D F p) (hSys : System G D F)
    (hm : MassParameters p) (hh : FiberHypotheses G D F p)
    (hc : ComparisonParameters p) (hb : BallBound G p.Rint p.Cint)
    {a b : Grp} (u : LabeledRoute G D a) (v : LabeledRoute G D b)
    (σ : I ≃ J) (ha : SourceAccessible D u v σ) (x : I → P) :
    (∫⁻ ω, F.Φ univ ω *
      ((F.ZS (ract σ u.perm⁻¹) u.selected ω / F.ZS σ u.selected ω) *
       (F.ZS (ract σ v.perm⁻¹) v.selected ω / F.ZS σ v.selected ω)) ∂F.pathMeasure σ) ≤
    ENNReal.ofReal (p.G ^ (u.selected ∩ v.selected).card *
      encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some v.1.toRoute))) *
      F.Z (ract σ (u.perm⁻¹ * v.perm⁻¹)) := by
  let U := u.selected ∪ v.selected
  let τ := ract σ (u.perm⁻¹ * v.perm⁻¹)
  let C := ENNReal.ofReal (p.G ^ (u.selected ∩ v.selected).card *
    encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some v.1.toRoute)))
  have hF := hSys.2.2.1
  letI (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  have hratio (ρ : I ≃ J) (S : Finset I) :
      Measurable (fun ω => F.ZS ρ S ω / F.ZS σ S ω) := by
    simp only [div_eq_mul_inv]
    exact (measurable_ZS F hF ρ S).mul (measurable_ZS F hF σ S).inv
  rw [split_test F hF σ U (f := fun ω =>
    (F.ZS (ract σ u.perm⁻¹) u.selected ω / F.ZS σ u.selected ω) *
    (F.ZS (ract σ v.perm⁻¹) v.selected ω / F.ZS σ v.selected ω))
    ((hratio _ _).mul (hratio _ _)) x]
  have heq (ω : I → P) : lmarginal (fun i => F.K i (σ i)) U
      (fun z => F.Φ U z *
        ((F.ZS (ract σ u.perm⁻¹) u.selected z / F.ZS σ u.selected z) *
         (F.ZS (ract σ v.perm⁻¹) v.selected z / F.ZS σ v.selected z))) ω =
      fourIntegral D F u v σ ω := by
    unfold fourIntegral
    congr 1
    funext z
    ring
  simp_rw [heq]
  have hoff : ∀ i ∈ Uᶜ, F.K i (σ i) = F.K i (τ i) := by
    intro i hi
    rw [show τ i = σ i from composed_off u v σ i hi]
  calc
    lmarginal (fun i => F.K i (σ i)) Uᶜ
        (fun ω => F.Φin Uᶜ ω * fourIntegral D F u v σ ω) x ≤
      lmarginal (fun i => F.K i (σ i)) Uᶜ
        (fun ω => C * (F.Φin Uᶜ ω * F.ZS τ U ω)) x := by
      apply marginal_mono_permitted F hF σ Uᶜ x
      intro ω hω
      have h := (hfour hSys hm hh hc hb a b u v σ ω ha hω).2
      calc
        F.Φin Uᶜ ω * fourIntegral D F u v σ ω ≤
            F.Φin Uᶜ ω * (C * F.ZS τ U ω) := mul_le_mul_right h _
        _ = C * (F.Φin Uᶜ ω * F.ZS τ U ω) := by ring
    _ = C * lmarginal (fun i => F.K i (σ i)) Uᶜ
        (fun ω => F.Φin Uᶜ ω * F.ZS τ U ω) x :=
      marginal_mul (fun _ _ _ => rfl)
        ((measurable_Φin F hF Uᶜ).mul (measurable_ZS F hF τ U)) x
    _ = C * F.Z τ := by
      rw [marginal_congr_measure hoff, ← partition_split F hF τ U x]

theorem matching_term_bound (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData)
    (hfour : FourIntegralStatement G D F p) (hSys : System G D F)
    (hm : MassParameters p) (hh : FiberHypotheses G D F p)
    (hc : ComparisonParameters p) (hb : BallBound G p.Rint p.Cint)
    {a b : Grp} (u : LabeledRoute G D a) (v : LabeledRoute G D b)
    (Γ Γ' : Skel) (σ : I ≃ J) (x : I → P) :
    (∫⁻ ω, F.Φ univ ω * (incoming D F RM u Γ σ ω * incoming D F RM v Γ' σ ω)
      ∂F.pathMeasure σ) ≤
    ENNReal.ofReal (p.G ^ (u.selected ∩ v.selected).card *
      encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some v.1.toRoute))) *
      (F.Z (ract σ (u.perm⁻¹ * v.perm⁻¹)) *
        (u.R RM (ract σ u.perm⁻¹) Γ * v.R RM (ract σ v.perm⁻¹) Γ')) := by
  by_cases hu : u.R RM (ract σ u.perm⁻¹) Γ = 0
  · simp [incoming, Fiber.cDens, hu]
  by_cases hv : v.R RM (ract σ v.perm⁻¹) Γ' = 0
  · simp [incoming, Fiber.cDens, hv]
  have hF := hSys.2.2.1
  have ha : SourceAccessible D u v σ :=
    ⟨source_of_rate u _ Γ hu, source_of_rate v _ Γ' hv⟩
  have hratio (ρ : I ≃ J) (S : Finset I) :
      Measurable (fun ω => F.ZS ρ S ω / F.ZS σ S ω) := by
    simp only [div_eq_mul_inv]
    exact (measurable_ZS F hF ρ S).mul (measurable_ZS F hF σ S).inv
  have heq :
      (∫⁻ ω, F.Φ univ ω * (incoming D F RM u Γ σ ω * incoming D F RM v Γ' σ ω)
        ∂F.pathMeasure σ) =
      (u.R RM (ract σ u.perm⁻¹) Γ * v.R RM (ract σ v.perm⁻¹) Γ') *
        (∫⁻ ω, F.Φ univ ω *
          ((F.ZS (ract σ u.perm⁻¹) u.selected ω / F.ZS σ u.selected ω) *
           (F.ZS (ract σ v.perm⁻¹) v.selected ω / F.ZS σ v.selected ω))
          ∂F.pathMeasure σ) := by
    rw [← lintegral_const_mul _ (f := fun ω => F.Φ univ ω *
      ((F.ZS (ract σ u.perm⁻¹) u.selected ω / F.ZS σ u.selected ω) *
       (F.ZS (ract σ v.perm⁻¹) v.selected ω / F.ZS σ v.selected ω)))
      ((measurable_Φ F hF univ).mul ((hratio _ _).mul (hratio _ _)))]
    apply lintegral_congr
    intro ω
    unfold incoming Fiber.cDens
    simp only [div_eq_mul_inv]
    ring
  rw [heq]
  have h := mul_le_mul_right (conditional_to_partition G D F p hfour hSys hm hh hc hb
    u v σ ha x) (u.R RM (ract σ u.perm⁻¹) Γ * v.R RM (ract σ v.perm⁻¹) Γ')
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

end B10

/-- The exact frozen B10 contract, using the source-quadruple reindexing. -/
theorem node_b10 (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) : NodeB10Statement G D F RM p := by
  intro hReindex hMeasure _hReverse hfour hGood hc hb a b u v Γ Γ'
  have hSys := hGood.1
  have hF := hSys.2.2.1
  have hμ := hMeasure hSys.2.2
  haveI : IsProbabilityMeasure F.μE := hμ.1
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure F.μE
  let C := ENNReal.ofReal (p.G ^ (u.selected ∩ v.selected).card *
    encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some v.1.toRoute)))
  have hmean := hμ.2.2.1
  have hmatching :
      F.mean (fun σ _ => u.R RM (ract σ v.perm) Γ *
        v.R RM (ract σ (conjugate u.perm v.perm)) Γ') =
      F.Ξ⁻¹ * ∑ σ : I ≃ J, F.Z σ *
        (u.R RM (ract σ v.perm) Γ *
          v.R RM (ract σ (conjugate u.perm v.perm)) Γ') := by
    rw [hmean _ (fun _ => measurable_const)]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    exact lintegral_mul_const _ (B10.measurable_Φ F hF univ)
  calc
    F.ip (incoming D F RM u Γ) (incoming D F RM v Γ') =
        F.Ξ⁻¹ * ∑ σ : I ≃ J, ∫⁻ ω, F.Φ univ ω *
          (incoming D F RM u Γ σ ω * incoming D F RM v Γ' σ ω)
          ∂F.pathMeasure σ :=
      hmean _ (fun σ => (B10.measurable_incoming F hF RM u Γ σ).mul
        (B10.measurable_incoming F hF RM v Γ' σ))
    _ ≤ F.Ξ⁻¹ * ∑ σ : I ≃ J, C *
        (F.Z (ract σ (u.perm⁻¹ * v.perm⁻¹)) *
          (u.R RM (ract σ u.perm⁻¹) Γ * v.R RM (ract σ v.perm⁻¹) Γ')) := by
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro σ _
      exact B10.matching_term_bound G D F RM p hfour hSys hGood.2.1 hGood.2.2.1
        hc hb u v Γ Γ' σ x.paths
    _ = C * (F.Ξ⁻¹ * ∑ σ : I ≃ J, F.Z (ract σ (u.perm⁻¹ * v.perm⁻¹)) *
        (u.R RM (ract σ u.perm⁻¹) Γ * v.R RM (ract σ v.perm⁻¹) Γ')) := by
      rw [← Finset.mul_sum]
      ring
    _ = C * (F.Ξ⁻¹ * ∑ σ : I ≃ J, F.Z σ *
        (u.R RM (ract σ v.perm) Γ *
          v.R RM (ract σ (conjugate u.perm v.perm)) Γ')) := by
      rw [hReindex u.perm v.perm
        (fun τ σ₁ σ₂ => F.Z τ * (u.R RM σ₁ Γ * v.R RM σ₂ Γ'))]
    _ = C * F.mean (fun σ _ => u.R RM (ract σ v.perm) Γ *
        v.R RM (ract σ (conjugate u.perm v.perm)) Γ') := by rw [hmatching]

end SFLean.Surgery
