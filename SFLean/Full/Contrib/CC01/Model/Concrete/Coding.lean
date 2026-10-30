module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Family
public import SFLean.Full.Contrib.CC01.Model.Concrete.Structure

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

def CoordinateAt (d : Context) (B : Bundle d) : Prop :=
  Measurable B.state ∧ Measurable B.state.symm ∧ Measurable B.exposure ∧
  Measurable B.exposure.symm ∧
  B.data.seed.μ = (markedSlab d.parameters).map B.state ∧
  (∀ᵐ z ∂markedSlab d.parameters,
    B.data.seed.exposed (B.state z) = B.exposure (expose d.parameters z)) ∧
  (∀ E, B.data.seed.cond (B.exposure E) = (conditionalKernel d.parameters E).map B.state) ∧
  ∀ z, B.data.project (B.state z) = z.1.2.2

def BorelAt (d : Context) (B : Bundle d) : Prop :=
  (base d B.data).MeasurableFamilyLaws ∧ Countable B.data.seed.Cell ∧
  StandardBorelSpace B.data.seed.Exp ∧ StandardBorelSpace B.data.seed.X ∧
  StandardBorelSpace B.data.seed.Path ∧ Measurable B.data.seed.exposed

def RowsAt (d : Context) (B : Bundle d) : Prop :=
  let S := base d B.data
  (∀ E, Nonempty (S.I E ≃ S.J E)) ∧
  (∀ E, (S.rows E).Λact = S.active ∧ (S.rows E).M = S.M ∧
    (S.rows E).mstar = S.mst ∧ SFLean.Surgery.RowLaws (S.rows E) ∧
    (∀ i, (S.rows E).grp i ∈ Finset.Icc 1 S.m) ∧
    Measurable (S.embed E) ∧ (∀ y, S.exposed (S.embed E y) = E) ∧
    (∀ x, S.exposed x = E → ∃ y, S.embed E y = x) ∧ Function.Injective (S.embed E)) ∧
  ∀ x, S.embed (S.exposed x) (S.decode x) = x

def FiberAt (d : Context) (B : Bundle d) : Prop :=
  ∀ E, SFLean.Surgery.FiberLaws (B.data.seed.fiber E)

theorem ready_coordinate (d : Context) (hd : d.ready) : CoordinateAt d (readyBundle d hd) := by
  let p := d.parameters
  let hs := d.standing hd
  let e := stateEquiv p hs
  change Measurable e ∧ Measurable e.symm ∧ Measurable (id : Exposed p → Exposed p) ∧
    Measurable (id : Exposed p → Exposed p) ∧
    (markedSlab p).map e = (markedSlab p).map e ∧
    (∀ᵐ z ∂markedSlab p, (e z).val.1 = expose p z) ∧
    (∀ E, ((conditionalKernel p).map e) E = (conditionalKernel p E).map e) ∧
    ∀ z, project d e (e z) = z.1.2.2
  refine ⟨e.measurable, e.symm.measurable, measurable_id, measurable_id, rfl, ?_,
    fun E => Kernel.map_apply _ e.measurable E, ?_⟩
  · filter_upwards [SFLean.Full.W.LNX034.markedSlab_selected p hs.1.1] with z hz
    rw [stateEquiv_selected p hs z hz]
    rfl
  · intro z
    change (e.symm (e z)).1.2.2 = z.1.2.2
    rw [e.symm_apply_apply]

theorem ready_borel_coding (d : Context) (hd : d.ready) : BorelAt d (readyBundle d hd) := by
  let p := d.parameters
  let hs := d.standing hd
  let e := stateEquiv p hs
  letI := exposed_standardBorel p
  letI := coordinates_standardBorel p
  refine ⟨measurable_family d hs e, ?_, ?_, ?_, ?_, ?_⟩
  · exact (inferInstance : Countable SFLean.Full.Routes.Vertex)
  · exact (inferInstance : StandardBorelSpace (Exposed p))
  · exact (inferInstance : StandardBorelSpace (Coordinates p))
  · exact (inferInstance : StandardBorelSpace Path)
  · exact measurable_fst.comp measurable_subtype_coe

theorem ready_row_coding (d : Context) (hd : d.ready) : RowsAt d (readyBundle d hd) := by
  let p := d.parameters
  let hs := d.standing hd
  let e := stateEquiv p hs
  have hM : 0 < p.perCell := by
    have h := (group_bounds _ _ hd.1.1.1).1
    change 0 < d.choices.M
    omega
  refine ⟨fun E => ⟨labelEquiv p E⟩, ?_, ?_⟩
  · intro E
    refine ⟨rfl, rfl, rfl, row_laws d hd e E, group_range p hM E,
      measurable_embedState p E, fun _ => rfl, ?_, embedState_injective p E⟩
    intro q hq
    change q.val.1 = E at hq
    subst E
    exact ⟨decodeState p q, embed_decode p q⟩
  · exact embed_decode p

theorem ready_fiber_borel (d : Context) (hd : d.ready) : FiberAt d (readyBundle d hd) := by
  exact fiber_laws d (d.standing hd) (stateEquiv d.parameters (d.standing hd))

theorem coordinate : CoordinateStatement F C := by
  intro _ d hd
  change CoordinateAt d (bundle d)
  exact (congrArg (CoordinateAt d) (bundle_ready d hd)).mpr (ready_coordinate d hd)

theorem borel_coding : BorelCodingStatement F := by
  intro _ d hd
  change BorelAt d (bundle d)
  exact (congrArg (BorelAt d) (bundle_ready d hd)).mpr (ready_borel_coding d hd)

theorem row_coding : RowCodingStatement F := by
  intro _ d hd
  change RowsAt d (bundle d)
  exact (congrArg (RowsAt d) (bundle_ready d hd)).mpr (ready_row_coding d hd)

theorem fiber_borel : FiberBorelStatement F := by
  intro _ d hd
  change FiberAt d (bundle d)
  exact (congrArg (FiberAt d) (bundle_ready d hd)).mpr (ready_fiber_borel d hd)

end SFLean.Full.Contrib.CC01.Model.Concrete
