module

public import SFLean.Full.Contrib.CC01.CFK.Leaves

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open SFLean.Full.Defs SFLean.Full.Operators
open scoped Topology

namespace SFLean.Full.W.CC01.CFK

open SFLean.Full.Contrib.CC01.CFK

attribute [local instance] formComplete

theorem laplaceResolvent_of_weak (hw : ContainerLaplaceWeakStatement) :
    ContainerLaplaceResolventStatement := by
  intro N hN U a hU hb ha hne f
  obtain ⟨u, hu, he⟩ := hw N hN U a hU hb ha hne f
  have hu' : u = (formEmbedding N U a).adjoint f := by
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, form_inner]
    exact (add_comm _ _).trans (he v)
  rw [← hu, hu']
  rfl

theorem laplaceWeak_of_resolvent (hR : ContainerLaplaceResolventStatement) :
    ContainerLaplaceWeakStatement := by
  intro N hN U a hU hb ha hne f
  refine ⟨(formEmbedding N U a).adjoint f, ?_, ?_⟩
  · exact (hR N hN U a hU hb ha hne f).symm
  · exact formResolvent_weak N U a f

theorem laplaceResolvent_iff_weak :
    ContainerLaplaceResolventStatement ↔ ContainerLaplaceWeakStatement :=
  ⟨laplaceWeak_of_resolvent, laplaceResolvent_of_weak⟩

end SFLean.Full.W.CC01.CFK
