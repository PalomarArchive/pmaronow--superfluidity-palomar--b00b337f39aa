module

public import SFLean.Full.Contrib.CC01.Model.Row.CodedReadout

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI SFLean.Full.NCRI.Local SFLean.Surgery

def bridgeTest (δ : Duration) (f : (R3 × R3) × Path → ℝ≥0∞)
    (z : (R3 × R3) × Path) : ℝ≥0∞ :=
  ∫⁻ w, f (z.1,w) ∂boundedRowKernel δ z.1

theorem measurable_bridgeTest (δ : Duration) (f : (R3 × R3) × Path → ℝ≥0∞)
    (hf : Measurable f) : Measurable (bridgeTest δ f) := by
  letI := boundedRowKernel_finite δ
  exact (hf.lintegral_kernel_prod_right' (κ := boundedRowKernel δ)).comp measurable_fst

theorem mean_sum {I J P A : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [MeasurableSpace P] [Fintype A]
    (F : Fiber I J P) (f : A → (I ≃ J) → (I → P) → ℝ≥0∞)
    (hf : ∀ k τ, Measurable (f k τ)) :
    F.mean (fun τ ω => ∑ k, f k τ ω) = ∑ k, F.mean (f k) := by
  exact lintegral_finsetSum _ (fun k _ => measurable_state_test _ (hf k))

theorem qAct_sum {I J P A : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [MeasurableSpace P] [Fintype A]
    (F : Fiber I J P) (hF : FiberLaws F) (S : Finset I) (π : Equiv.Perm I)
    (rt : (I ≃ J) → ℝ≥0∞) (f : A → (I ≃ J) → (I → P) → ℝ≥0∞)
    (hf : ∀ k τ, Measurable (f k τ)) (σ : I ≃ J) (ω : I → P) :
    F.qAct S π rt (fun τ z => ∑ k, f k τ z) σ ω = ∑ k, F.qAct S π rt (f k) σ ω := by
  unfold Fiber.qAct lmarginal
  simp_rw [Finset.mul_sum]
  have hm : (∫⁻ y : S → P, ∑ k,
      F.Φ S (Function.updateFinset ω S y) * f k (ract σ π) (Function.updateFinset ω S y)
      ∂Measure.pi fun i : S => F.K i.val (ract σ π i.val)) =
      ∑ k, ∫⁻ y : S → P,
        F.Φ S (Function.updateFinset ω S y) * f k (ract σ π) (Function.updateFinset ω S y)
        ∂Measure.pi fun i : S => F.K i.val (ract σ π i.val) :=
    lintegral_finsetSum _ (fun k _ =>
      (((B10.measurable_Φ F hF S).mul (hf k (ract σ π))).comp measurable_updateFinset))
  rw [hm]
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]

def occurrenceAction (d : Context) (E : Exposed d.parameters) (a : ℕ)
    (u : LabeledRoute (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d E) a)
    (Γ : SFLean.Full.Routes.AreaSeed d.H) (side : Bool)
    (i : ↥(Concrete.rowSet d.parameters E)) (f : (R3 × R3) × Path → ℝ≥0∞)
    (τ : ↥(Concrete.rowSet d.parameters E) ≃ ↥(Concrete.slotSet d.parameters E))
    (ω : ↥(Concrete.rowSet d.parameters E) → Path) : ℝ≥0∞ :=
  let F := Concrete.localFiber d.parameters E
  let rt := fun σ => u.R (SFLean.Full.Routes.areaRouteMap d.H (Concrete.corner d)) σ Γ
  if side then F.qAct u.selected u.perm rt (fiberRowTest d E i f) τ ω
  else F.qAct u.selected u.perm rt (fun _ _ => 1) τ ω * fiberRowTest d E i f τ ω

theorem measurable_occurrenceAction (d : Context) (E : Exposed d.parameters) (a : ℕ)
    (u : LabeledRoute (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d E) a)
    (Γ : SFLean.Full.Routes.AreaSeed d.H) (side : Bool)
    (i : ↥(Concrete.rowSet d.parameters E)) (f : (R3 × R3) × Path → ℝ≥0∞)
    (hf : Measurable f) (τ : ↥(Concrete.rowSet d.parameters E) ≃ ↥(Concrete.slotSet d.parameters E)) :
    Measurable (occurrenceAction d E a u Γ side i f τ) := by
  have ht : ∀ σ, Measurable (fiberRowTest d E i f σ) := fun σ =>
    hf.comp (measurable_const.prodMk (measurable_pi_apply i))
  unfold occurrenceAction
  cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact (B7.measurable_qact _ (Concrete.localFiber_laws d.parameters E) _ _ _
      (fun _ => measurable_const) τ).mul (ht τ)
  · exact B7.measurable_qact _ (Concrete.localFiber_laws d.parameters E) _ _ _ ht τ

theorem occurrenceAction_mean_le (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready)
    (E : Exposed d.parameters) (hE : attained d.parameters E) (a : ℕ)
    (u : LabeledRoute (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d E) a)
    (Γ : SFLean.Full.Routes.AreaSeed d.H) (side : Bool)
    (i : ↥(Concrete.rowSet d.parameters E)) (hi : i ∈ u.selected)
    (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f) :
    ENNReal.ofReal (lowerRowMass d.choices.t.val/2) *
        (Concrete.localFiber d.parameters E).mean (occurrenceAction d E a u Γ side i f) ≤
      (Concrete.localFiber d.parameters E).mean
        (occurrenceAction d E a u Γ side i (bridgeTest d.duration f)) := by
  cases side
  · exact source_refresh_row_le hLocal d hd E hE a u Γ i hi f hf
  · exact target_refresh_row_le hLocal d hd E hE a u Γ i hi f hf

theorem markedSum_coded (d : Context) (hs : standing d.parameters)
    (E : Exposed d.parameters) (a : ℕ) (Γ : SFLean.Full.Routes.AreaSeed d.H)
    (x : Concrete.LocalState d.parameters E) (side : Bool)
    (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f) :
    Move.markedSum (Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)) E a Γ
        (Concrete.embedState d.parameters E x) x (codedRowSum d hs side f) =
      ∑ u : LabeledRoute (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d E) a,
        ∑ k : Fin u.1.toRoute.cells.length,
          occurrenceAction d E a u Γ side (u.2 k).val f x.matching x.paths := by
  unfold Move.markedSum
  apply Finset.sum_congr rfl
  intro u _
  change (Concrete.localFiber d.parameters E).qAct u.selected u.perm
    (fun τ => u.R (SFLean.Full.Routes.areaRouteMap d.H (Concrete.corner d)) τ Γ)
    (fun τ ω => codedRowSum d hs side f (Move.routeMark
      (Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)) E u)
      (Concrete.embedState d.parameters E x,Concrete.embedState d.parameters E ⟨τ,ω⟩))
    x.matching x.paths = _
  simp_rw [codedRowSum_embed d hs E a u]
  cases side
  · simp only [Bool.false_eq_true, ite_false]
    rw [qAct_constant _ (Concrete.localFiber_laws d.parameters E)]
    simp only [occurrenceAction, Bool.false_eq_true, ite_false, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  · simp only [ite_true, occurrenceAction]
    exact qAct_sum _ (Concrete.localFiber_laws d.parameters E) _ _ _
      (fun k => fiberRowTest d E (u.2 k).val f)
      (fun k τ => hf.comp (measurable_const.prodMk (measurable_pi_apply _))) _ _

theorem mean_route_actions (d : Context) (E : Exposed d.parameters) (a : ℕ)
    (Γ : SFLean.Full.Routes.AreaSeed d.H) (side : Bool)
    (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f) :
    (Concrete.localFiber d.parameters E).mean
      (fun τ ω => ∑ u : LabeledRoute (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d E) a,
        ∑ k : Fin u.1.toRoute.cells.length,
          occurrenceAction d E a u Γ side (u.2 k).val f τ ω) =
      ∑ u : LabeledRoute (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d E) a,
        ∑ k : Fin u.1.toRoute.cells.length,
          (Concrete.localFiber d.parameters E).mean (occurrenceAction d E a u Γ side (u.2 k).val f) := by
  rw [mean_sum (Concrete.localFiber d.parameters E)
    (fun u τ ω => ∑ k : Fin u.1.toRoute.cells.length,
      occurrenceAction d E a u Γ side (u.2 k).val f τ ω)
    (fun u τ => Finset.measurable_sum _ (fun k _ =>
      measurable_occurrenceAction d E a u Γ side (u.2 k).val f hf τ))]
  apply Finset.sum_congr rfl
  intro u _
  exact mean_sum (Concrete.localFiber d.parameters E)
    (fun k => occurrenceAction d E a u Γ side (u.2 k).val f)
    (fun k τ => measurable_occurrenceAction d E a u Γ side (u.2 k).val f hf τ)

theorem fiber_occurrence_bound (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready)
    (E : Exposed d.parameters) (hE : attained d.parameters E)
    (a : ℕ) (Γ : SFLean.Full.Routes.AreaSeed d.H) (side : Bool)
    (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f) :
    let hs := d.standing hd
    let S := Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)
    ENNReal.ofReal (lowerRowMass d.choices.t.val/2) *
      (∫⁻ x, Move.markedSum S E a Γ (S.embed E x) x (codedRowSum d hs side f)
        ∂(Concrete.localFiber d.parameters E).μE) ≤
      ∫⁻ x, Move.markedSum S E a Γ (S.embed E x) x
        (codedRowSum d hs side (bridgeTest d.duration f))
        ∂(Concrete.localFiber d.parameters E).μE := by
  change ENNReal.ofReal (lowerRowMass d.choices.t.val/2) *
      (∫⁻ x, Move.markedSum (Concrete.seed d (d.standing hd)
        (Concrete.stateEquiv d.parameters (d.standing hd))) E a Γ
        (Concrete.embedState d.parameters E x) x (codedRowSum d (d.standing hd) side f)
        ∂(Concrete.localFiber d.parameters E).μE) ≤
      ∫⁻ x, Move.markedSum (Concrete.seed d (d.standing hd)
        (Concrete.stateEquiv d.parameters (d.standing hd))) E a Γ
        (Concrete.embedState d.parameters E x) x
        (codedRowSum d (d.standing hd) side (bridgeTest d.duration f))
        ∂(Concrete.localFiber d.parameters E).μE
  simp_rw [markedSum_coded d (d.standing hd) E a Γ _ side f hf,
    markedSum_coded d (d.standing hd) E a Γ _ side (bridgeTest d.duration f)
      (measurable_bridgeTest d.duration f hf)]
  change ENNReal.ofReal (lowerRowMass d.choices.t.val/2) *
      (Concrete.localFiber d.parameters E).mean
        (fun τ ω => ∑ u : LabeledRoute (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d E) a,
          ∑ k : Fin u.1.toRoute.cells.length,
            occurrenceAction d E a u Γ side (u.2 k).val f τ ω) ≤
      (Concrete.localFiber d.parameters E).mean
        (fun τ ω => ∑ u : LabeledRoute (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d E) a,
          ∑ k : Fin u.1.toRoute.cells.length,
            occurrenceAction d E a u Γ side (u.2 k).val (bridgeTest d.duration f) τ ω)
  rw [mean_route_actions d E a Γ side f hf,
    mean_route_actions d E a Γ side _ (measurable_bridgeTest d.duration f hf), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  exact occurrenceAction_mean_le hLocal d hd E hE a u Γ side (u.2 k).val
    ((a3_mem_selected_iff u.2 _).mpr ⟨k,rfl⟩) f hf

end SFLean.Full.Contrib.CC01.Model.Row
