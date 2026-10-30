module

public import SFLean.Full.Magnetic.SemigroupNodes
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.MGX103
open SFLean.Full.Magnetic SFLean.Full.Defs

theorem continuous_projectedPath (p : Problem) :
    Continuous (Paths.projectedPath p.N p.M) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : Paths.ContainerPath p.N × Paths.Time =>
    fun i c => (z.1 z.2 i c : AddCircle p.M.val))
  fun_prop

theorem measurable_chartPath (p : Problem) : Measurable (chartPath p) := by
  classical
  let : Fact (0 < p.M.val) := ⟨p.M.property⟩
  let H : Set (Paths.ContainerPath p.N) :=
    {y | ∀ s i c, y s i c ∈ Ico 0 p.M.val}
  have hH : MeasurableSet H := by
    have hlow : IsClosed {y : Paths.ContainerPath p.N | ∀ s i c, 0 ≤ y s i c} := by
      simp only [ofPred_forall]
      refine isClosed_iInter fun s => isClosed_iInter fun i => isClosed_iInter fun c => ?_
      exact isClosed_le continuous_const (by fun_prop)
    have hupper : IsOpen {X : Paths.Start p.N | ∀ i c, X i c < p.M.val} := by
      simp only [ofPred_forall]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun c => ?_
      exact isOpen_lt (by fun_prop) continuous_const
    have heq : H = {y : Paths.ContainerPath p.N | ∀ s i c, 0 ≤ y s i c} ∩
        {y : Paths.ContainerPath p.N |
          Set.range y ⊆ {X : Paths.Start p.N | ∀ i c, X i c < p.M.val}} := by
      ext y
      simp only [H, mem_ofPred_eq, mem_Ico, mem_inter_iff, range_subset_iff, forall_and]
    rw [heq]
    exact hlow.measurableSet.inter
      (ContinuousMap.isOpen_setOfPred_range_subset hupper).measurableSet
  let F : H → Path p := fun y => Paths.projectedPath p.N p.M y.val
  have hinj : Function.Injective F := by
    intro y z hyz
    apply Subtype.ext
    ext s i c
    have he := congrArg (fun x : Path p => x s i c) hyz
    have hy := AddCircle.equivIco_coe_of_mem (p := p.M.val) (a := 0)
      (by simpa using y.property s i c)
    have hz := AddCircle.equivIco_coe_of_mem (p := p.M.val) (a := 0)
      (by simpa using z.property s i c)
    exact hy.symm.trans ((congrArg
      (fun a : AddCircle p.M.val => (AddCircle.equivIco p.M.val 0 a).val) he).trans hz)
  have hF : MeasurableEmbedding F :=
    (continuous_projectedPath p).continuousOn.measurableEmbedding hH
      (Set.injOn_iff_injective.mpr hinj)
  let : Nonempty H := ⟨⟨0, by intro s i c; exact ⟨le_rfl, p.M.property⟩⟩⟩
  have hrep (y : H) :
      (fun s => Paths.representative p.N p.M (F y s)) = fun s => y.val s := by
    funext s
    ext i c
    exact AddCircle.equivIco_coe_of_mem (by simpa using y.property s i c)
  have hchart (y : H) : chartPath p (F y) = y.val := by
    unfold chartPath
    simp only [hrep y, dite_eq_left y.val.continuous]
    rfl
  have hex (x : Path p)
      (hx : Continuous (fun s => Paths.representative p.N p.M (x s))) :
      x ∈ range F := by
    let y : H := ⟨⟨fun s => Paths.representative p.N p.M (x s), hx⟩,
      by
        intro s i c
        change (QuotientAddGroup.equivIcoMod p.M.property 0 (x s i c)).val ∈ Ico 0 p.M.val
        simpa only [zero_add] using
          (QuotientAddGroup.equivIcoMod p.M.property 0 (x s i c)).property⟩
    refine ⟨y, ?_⟩
    ext s i c
    exact AddCircle.coe_equivIco
  have heq : chartPath p = fun x =>
      if x ∈ range F then (hF.invFun x).val else 0 := by
    funext x
    by_cases hx : x ∈ range F
    · obtain ⟨y, rfl⟩ := hx
      rw [ite_eq_left (mem_range_self y), hF.leftInverse_invFun y, hchart y]
    · have hn : ¬ Continuous (fun s => Paths.representative p.N p.M (x s)) :=
        fun h => hx (hex x h)
      simp only [chartPath, dite_eq_right hn, ite_eq_right hx]
  rw [heq]
  exact Measurable.ite hF.measurableSet_range
    (measurable_subtype_coe.comp hF.measurable_invFun) measurable_const

end SFLean.Full.W.MGX103
