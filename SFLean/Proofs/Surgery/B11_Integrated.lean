module

public import SFLean.Proofs.Surgery.B11_Conditional

@[expose] public section

/-! Equation (7.14), under the explicitly named fixed-fiber law. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery.B11
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp} (F : Fiber I J P)

theorem incoming_measurable (hF : FiberLaws F) (RM : RouteMap G Skel)
    {a : Grp} (u : LabeledRoute G D a) (Γ : Skel) (σ : I ≃ J) :
    Measurable (incoming D F RM u Γ σ) := by
  unfold incoming Fiber.cDens
  simp only [div_eq_mul_inv]
  exact (measurable_const.mul (FiberHelpers.measurable_ZS F hF _ _)).mul
    (FiberHelpers.measurable_ZS F hF _ _).inv

theorem phi_in_indep (S : Finset I) (x y : I → P)
    (hxy : ∀ i ∉ S, x i = y i) : F.Φin Sᶜ x = F.Φin Sᶜ y := by
  have hs : x ∈ F.passIn Sᶜ ↔ y ∈ F.passIn Sᶜ := by
    simp only [Fiber.passIn, Set.mem_setOf_eq, mem_compl]
    constructor
    · intro h i hi k hk hki
      rw [← hxy i hi, ← hxy k hk]; exact h i hi k hk hki
    · intro h i hi k hk hki
      rw [hxy i hi, hxy k hk]; exact h i hi k hk hki
  unfold Fiber.Φin
  by_cases hx : x ∈ F.passIn Sᶜ
  · simp [hx, hs.mp hx]
  · have hy : y ∉ F.passIn Sᶜ := fun hy => hx (hs.mpr hy)
    simp [hx, hy]

theorem integral_four (hF : FiberLaws F) (RM : RouteMap G Skel)
    {a b : Grp} (u : LabeledRoute G D a) (v : LabeledRoute G D b)
    (hd : Disjoint u.selected v.selected)
    (hc : ∀ i ∈ u.selected, ∀ k ∈ v.selected, F.ok i k = Set.univ)
    (Γ Γ' : Skel) (σ : I ≃ J) (x : I → P) :
    (∫⁻ ω, F.Φ univ ω * (incoming D F RM u Γ σ ω * incoming D F RM v Γ' σ ω)
      ∂F.pathMeasure σ) =
      lmarginal (fun i => F.K i (σ i)) (u.selected ∪ v.selected)ᶜ
        (fun ω => F.Φin (u.selected ∪ v.selected)ᶜ ω *
          (u.R RM (ract σ u.perm⁻¹) Γ * v.R RM (ract σ v.perm⁻¹) Γ') *
            fourIntegral D F u v σ ω) x := by
  have hct := checks_symm F hF _ _ hc
  have hu (τ : I ≃ J) (y z : I → P) (hyz : ∀ i ∉ u.selected ∪ v.selected, y i = z i) :=
    zs_indep_union F τ u.selected v.selected hd hc y z hyz
  have hv (τ : I ≃ J) (y z : I → P) (hyz : ∀ i ∉ u.selected ∪ v.selected, y i = z i) :=
    zs_indep_union F τ v.selected u.selected hd.symm hct y z
      (fun i hi => hyz i (by simpa [union_comm] using hi))
  rw [(split_statement F hF).2.2.2 σ (u.selected ∪ v.selected)
    (g := fun ω => incoming D F RM u Γ σ ω * incoming D F RM v Γ' σ ω)
    ((incoming_measurable F hF RM u Γ σ).mul (incoming_measurable F hF RM v Γ' σ))
    (fun y z hyz => by
      unfold incoming Fiber.cDens
      rw [hu _ y z hyz, hu σ y z hyz, hv _ y z hyz, hv σ y z hyz]) x]
  apply congrArg (fun f => lmarginal (fun i => F.K i (σ i)) (u.selected ∪ v.selected)ᶜ f x)
  funext ω
  rw [four_factor F hF u v hd hc σ ω]
  unfold incoming Fiber.cDens
  simp only [div_eq_mul_inv]
  ring

theorem integral_exact {p : ComparisonData}
    (hI : LemSurgeryInsertionPart1Statement G D F p.ηglob)
    (hM : FiberMeasureStatement F) (hS : System G D F) (hp : MassParameters p)
    (h2 : H2at G D F p.zlo p.zhi) (h3 : H3at G D F p.ηglob)
    (RM : RouteMap G Skel) {a b : Grp} (u : LabeledRoute G D a) (v : LabeledRoute G D b)
    (hd : Disjoint u.selected v.selected)
    (hc : ∀ i ∈ u.selected, ∀ k ∈ v.selected, F.ok i k = Set.univ)
    (Γ Γ' : Skel) (σ : I ≃ J) (x : I → P) :
    (∫⁻ ω, F.Φ univ ω * (incoming D F RM u Γ σ ω * incoming D F RM v Γ' σ ω)
      ∂F.pathMeasure σ) =
      ∫⁻ ω, F.Φ univ ω *
        (u.R RM (ract σ u.perm⁻¹) Γ * v.R RM (ract σ v.perm⁻¹) Γ')
          ∂F.pathMeasure (ract σ (u.perm⁻¹ * v.perm⁻¹)) := by
  have hF := hS.2.2.1
  letI (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  rw [integral_four F hF RM u v hd hc Γ Γ' σ x]
  have he (ω : I → P) (hω : F.PermittedOn σ (u.selected ∪ v.selected)ᶜ ω) :
      F.Φin (u.selected ∪ v.selected)ᶜ ω *
        (u.R RM (ract σ u.perm⁻¹) Γ * v.R RM (ract σ v.perm⁻¹) Γ') *
          fourIntegral D F u v σ ω =
      F.Φin (u.selected ∪ v.selected)ᶜ ω *
        (u.R RM (ract σ u.perm⁻¹) Γ * v.R RM (ract σ v.perm⁻¹) Γ') *
          F.ZS (ract σ (u.perm⁻¹ * v.perm⁻¹)) (u.selected ∪ v.selected) ω := by
    by_cases hu : u.R RM (ract σ u.perm⁻¹) Γ = 0
    · simp [hu]
    by_cases hv : v.R RM (ract σ v.perm⁻¹) Γ' = 0
    · simp [hv]
    rw [conditional_exact F hI hM hS hp h2 h3 u v hd hc σ ω
      ⟨access_of_rate_ne_zero u RM _ Γ hu, access_of_rate_ne_zero v RM _ Γ' hv⟩ hω]
  have heq : lmarginal (fun i => F.K i (σ i)) (u.selected ∪ v.selected)ᶜ
      (fun ω => F.Φin (u.selected ∪ v.selected)ᶜ ω *
        (u.R RM (ract σ u.perm⁻¹) Γ * v.R RM (ract σ v.perm⁻¹) Γ') *
          fourIntegral D F u v σ ω) x =
      lmarginal (fun i => F.K i (σ i)) (u.selected ∪ v.selected)ᶜ
      (fun ω => F.Φin (u.selected ∪ v.selected)ᶜ ω *
        (u.R RM (ract σ u.perm⁻¹) Γ * v.R RM (ract σ v.perm⁻¹) Γ') *
          F.ZS (ract σ (u.perm⁻¹ * v.perm⁻¹)) (u.selected ∪ v.selected) ω) x := by
    have hnull : ∀ i ∈ (u.selected ∪ v.selected)ᶜ,
        F.K i (σ i) (F.permitted i (σ i))ᶜ = 0 := fun i _ => hF.2.2.1 i (σ i)
    apply le_antisymm
    · exact lmarginal_mono_on hnull x (fun y hy _ => (he y hy).le)
    · exact lmarginal_mono_on hnull x (fun y hy _ => (he y hy).symm.le)
  rw [heq]
  have hoff : ∀ i ∈ (u.selected ∪ v.selected)ᶜ,
      F.K i (σ i) = F.K i (ract σ (u.perm⁻¹ * v.perm⁻¹) i) := by
    intro i hi
    have hn : i ∉ u.selected ∧ i ∉ v.selected := by simpa using hi
    simp [ract, Equiv.Perm.mul_apply, inv_off v i hn.2, inv_off u i hn.1]
  rw [lmarginal_congr_measure hoff]
  exact ((split_statement F hF).2.2.2 _ (u.selected ∪ v.selected)
    measurable_const (fun _ _ _ => rfl) x).symm

theorem integrated_exact {p : ComparisonData}
    (hI : LemSurgeryInsertionPart1Statement G D F p.ηglob)
    (hM : FiberMeasureStatement F) (hS : System G D F) (hp : MassParameters p)
    (h2 : H2at G D F p.zlo p.zhi) (h3 : H3at G D F p.ηglob)
    (RM : RouteMap G Skel) {a b : Grp} (u : LabeledRoute G D a) (v : LabeledRoute G D b)
    (hd : Disjoint u.selected v.selected)
    (hc : ∀ i ∈ u.selected, ∀ k ∈ v.selected, F.ok i k = Set.univ)
    (hconj : conjugate u.perm v.perm = u.perm) (Γ Γ' : Skel) :
    F.ip (incoming D F RM u Γ) (incoming D F RM v Γ') =
      F.mean (fun σ _ => u.R RM (ract σ v.perm) Γ * v.R RM (ract σ u.perm) Γ') := by
  have hF := hS.2.2.1
  have hx : Nonempty (I → P) := by
    by_contra hn
    haveI : IsEmpty (I → P) := not_nonempty_iff.mp hn
    have hz : F.Ξ = 0 := by simp [Fiber.Ξ, Fiber.Z]
    exact (ne_of_gt hS.2.2.2.1) hz
  obtain ⟨x⟩ := hx
  have hmean := (hM hS.2.2).2.2.1
  unfold Fiber.ip
  rw [hmean (fun σ ω => incoming D F RM u Γ σ ω * incoming D F RM v Γ' σ ω)
    (fun σ => (incoming_measurable F hF RM u Γ σ).mul
      (incoming_measurable F hF RM v Γ' σ)),
    hmean (fun σ _ => u.R RM (ract σ v.perm) Γ * v.R RM (ract σ u.perm) Γ')
      (fun _ => measurable_const)]
  congr 1
  simp_rw [integral_exact F hI hM hS hp h2 h3 RM u v hd hc Γ Γ' _ x]
  have hr := reindex_four u.perm v.perm (fun τ τ₁ τ₂ =>
    ∫⁻ ω, F.Φ univ ω * (u.R RM τ₁ Γ * v.R RM τ₂ Γ') ∂F.pathMeasure τ)
  simpa only [hconj] using hr

end SFLean.Surgery.B11
