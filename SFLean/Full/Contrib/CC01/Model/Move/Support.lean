module

public import SFLean.Full.Contrib.CC01.Model.Move.Mixture

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Full.NCRI SFLean.Full.NCRI.Local Concrete

def intrinsic (N : ℕ) (m : SFLean.Full.NCRI.Move N) : Prop :=
  3 ≤ routeLength m ∧ Set.InjOn (routeLabel m) (Iio (routeLength m))

theorem intrinsic_length_le {N : ℕ} (m : SFLean.Full.NCRI.Move N)
    (hm : intrinsic N m) : routeLength m ≤ N := by
  let label : Fin (routeLength m) → Fin N := fun k => routeLabel m k.val
  have hi : Function.Injective label := by
    intro k l he
    exact Fin.ext (hm.2 k.isLt l.isLt he)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective label hi

theorem measurableSet_intrinsic (N : ℕ) : MeasurableSet {m | intrinsic N m} := by
  have hi (k l : ℕ) : MeasurableSet {m : SFLean.Full.NCRI.Move N |
      k < routeLength m → l < routeLength m → routeLabel m k = routeLabel m l → k = l} := by
    have hk : MeasurableSet {m : SFLean.Full.NCRI.Move N | k < routeLength m} :=
      measurableSet_lt measurable_const measurable_snd.fst
    have hl : MeasurableSet {m : SFLean.Full.NCRI.Move N | l < routeLength m} :=
      measurableSet_lt measurable_const measurable_snd.fst
    have he : MeasurableSet {m : SFLean.Full.NCRI.Move N | routeLabel m k = routeLabel m l} :=
      measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_snd.snd.snd)
        ((measurable_pi_apply l).comp measurable_snd.snd.snd)
    have hh : MeasurableSet {m : SFLean.Full.NCRI.Move N | k = l} := by
      by_cases h : k = l <;> simp [h]
    exact hk.imp (hl.imp (he.imp hh))
  have he : {m : SFLean.Full.NCRI.Move N | intrinsic N m} =
      {m | 3 ≤ routeLength m} ∩ ⋂ k : ℕ, ⋂ l : ℕ,
        {m | k < routeLength m → l < routeLength m →
          routeLabel m k = routeLabel m l → k = l} := by
    ext m
    simp only [intrinsic, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter,
      Set.InjOn, Set.mem_Iio]
    constructor
    · rintro ⟨hlen,hi⟩
      exact ⟨hlen,fun k l hk hl => hi hk hl⟩
    · rintro ⟨hlen,hi⟩
      exact ⟨hlen,fun k hk l hl => hi k l hk hl⟩
  rw [he]
  exact (measurableSet_le measurable_const measurable_snd.fst).inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun l => hi k l)

theorem labeledMeasure_intrinsic (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)
    (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (Γ : SFLean.Full.Routes.AreaSeed d.H)
    (u : SFLean.Surgery.LabeledRoute (seed d hs e).geom
      ((seed d hs e).rows x.val.1) a) :
    ∀ᵐ m ∂labeledMeasure d hs e x a Γ u, intrinsic d.count m := by
  unfold labeledMeasure
  apply (ae_map_iff (measurable_refresh_move d hs e x a u).aemeasurable
    (measurableSet_intrinsic d.count)).2
  exact Filter.Eventually.of_forall fun w =>
    ⟨labeledMove_three_le d hs e x a u _, labeledMove_label_injective d hs e x a u _⟩

theorem moveMeasure_intrinsic (d : Context) (hd : d.ready)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)
    (hm : ∀ a ∈ Finset.Icc 1 (seed d (d.standing hd) e).m,
      Measurable (refreshFamily d (d.standing hd) e a)) :
    ∀ᵐ m ∂moveMeasure d (d.standing hd) e, intrinsic d.count m := by
  unfold moveMeasure
  apply Measure.ae_smul_measure
  apply ae_finsetSum_measure_iff.mpr
  intro a ha
  apply SFLean.Full.W.LNX034.ae_bind_of_ae _ _ (hm a ha) _ (measurableSet_intrinsic d.count)
  apply Filter.Eventually.of_forall
  intro z
  unfold refreshFamily
  split_ifs
  · apply ae_finsetSum_measure_iff.mpr
    intro u _
    exact labeledMeasure_intrinsic d (d.standing hd) e z.1 a z.2 u
  · simp

theorem intrinsic_support_of_refresh_measurable (hm : RefreshMeasurableStatement)
    (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) :
    ∀ᵐ m ∂(Concrete.F d).moves, intrinsic d.count m := by
  have h := moveMeasure_intrinsic d hd (stateEquiv d.parameters (d.standing hd)) (hm hLocal d hd)
  have h' : ∀ᵐ m ∂(readyBundle d hd).data.moves, intrinsic d.count m := h
  simpa only [Concrete.F, bundle_ready d hd] using h'

/-- The remaining physical clauses, without the already checked route-index clauses. -/
def physical {N : ℕ} (m : SFLean.Full.NCRI.Move N) : Prop :=
  (∀ k < routeLength m,
    source m 0 (routeLabel m k) ∈ cell (routeVertex m k) ∧
    dist (SFLean.Full.NCRI.center (routeVertex m k))
      (SFLean.Full.NCRI.center (routeVertex m ((k+1)%routeLength m))) = 1 ∧
    dist (source m 0 (routeLabel m k)) (source m 1 (routeLabel m k)) ≤ 40 ∧
    destination m 1 (routeLabel m k) = source m 1 (routeLabel m ((k+1)%routeLength m))) ∧
  (∀ i : Fin N, destination m 0 i = source m 0 i) ∧
  ∀ i : Fin N, (∀ k < routeLength m, routeLabel m k ≠ i) →
    particle (destination m) i = particle (source m) i

def PhysicalSupportStatement : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ᵐ m ∂(Concrete.F d).moves,
    physical m ∧ hasArea (source m) ∧ hasArea (destination m)

theorem move_support_of_physical_support (hm : RefreshMeasurableStatement)
    (hphys : PhysicalSupportStatement) : MoveSupportStatement Concrete.F := by
  intro hLocal d hd
  filter_upwards [intrinsic_support_of_refresh_measurable hm hLocal d hd,
    hphys hLocal d hd] with m hm hphys
  exact ⟨⟨by have := hm.1; omega, hm.2, hphys.1⟩, hphys.2⟩

end SFLean.Full.Contrib.CC01.Model.Move
