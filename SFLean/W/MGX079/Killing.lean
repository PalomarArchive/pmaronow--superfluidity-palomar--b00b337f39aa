module

public import SFLean.Full.Magnetic.OpenSetNodes
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX079
open SFLean.Full.Magnetic SFLean.Full.Defs

theorem project_representative (N : ℕ) (M : Length) (X : Paths.Configuration N M) :
    Paths.projectConfiguration N M (Paths.representative N M X) = X := by
  letI : Fact (0 < M.val) := ⟨M.property⟩
  funext i c
  exact AddCircle.coe_equivIco (p := M.val) (a := 0)

theorem representative_project (N : ℕ) (M : Length) (X : Paths.Start N)
    (hX : X ∈ interiorCube N M) :
    Paths.representative N M (Paths.projectConfiguration N M X) = X := by
  letI : Fact (0 < M.val) := ⟨M.property⟩
  funext i
  ext c
  exact AddCircle.equivIco_coe_of_mem (p := M.val) (a := 0)
    ⟨(hX i c).1.le, by simpa using (hX i c).2⟩

theorem representative_mem_cube (N : ℕ) (M : Length) (X : Paths.Configuration N M)
    (hX : X ∈ cell N M) : Paths.representative N M X ∈ interiorCube N M := by
  obtain ⟨Y, hY, rfl⟩ := hX
  rwa [representative_project N M Y hY]

theorem surviving_lift (hcell : R01CellStatement) (p : Problem) (hp : Valid p)
    (x : Paths.ContainerPath p.N)
    (hzero : x Paths.zeroTime =
      Paths.representative p.N p.M
        (Paths.projectConfiguration p.N p.M (x Paths.zeroTime)))
    (hx : ∀ s, Paths.projectConfiguration p.N p.M (x s) ∈ p.domain) :
    ∀ s, x s ∈ interiorCube p.N p.M := by
  let y := Paths.projectedPath p.N p.M x
  have hy : y ∈ survival p := hx
  have hchart := hcell p.N p.M |>.2.2 p rfl rfl y hy hp
  have he : chartPath p y = x := by
    ext s i c
    have hc₁ : Continuous (fun t => chartPath p y t i c) := by fun_prop
    have hc₂ : Continuous (fun t => x t i c) := by fun_prop
    have hproj : (fun t => ((chartPath p y t i c : ℝ) : AddCircle p.M.val)) =
        (fun t => ((x t i c : ℝ) : AddCircle p.M.val)) := by
      funext t
      rw [hchart t]
      exact congrFun (congrFun (project_representative p.N p.M (y t)) i) c
    have hz : chartPath p y Paths.zeroTime i c = x Paths.zeroTime i c := by
      rw [hchart Paths.zeroTime]
      exact congrArg (fun X : Paths.Start p.N => X i c) hzero.symm
    exact congrFun ((AddCircle.isCoveringMap_coe p.M.val).eq_of_comp_eq
      hc₁ hc₂ hproj Paths.zeroTime hz) s
  intro s
  rw [← he, hchart s]
  exact representative_mem_cube p.N p.M (y s)
    (hp.2.2.1 (subset_closure (hx s)))

theorem R05ContinuousKillingStatement_holds :
    SFLean.Full.Magnetic.R05ContinuousKillingStatement := by
  intro hcell p hp β X Y hX _
  have hend := (Paths.OAIBridge.euclidean_endpoint p.N β
    (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y)).2
  have hend' : ∀ᵐ x ∂Paths.euclideanBridge p.N β
      (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y),
      x Paths.zeroTime = Paths.representative p.N p.M X := by
    exact (Measure.ae_smul_measure hend _).mono fun _ h => h.1
  filter_upwards [hend'] with x hx
  constructor
  · intro hs
    have hz : x Paths.zeroTime = Paths.representative p.N p.M
        (Paths.projectConfiguration p.N p.M (x Paths.zeroTime)) := by
      rw [hx, project_representative]
    have hc := surviving_lift hcell p hp x hz hs
    intro s
    exact ⟨hc s, hs s⟩
  · intro hs s
    exact (hs s).2

end SFLean.Full.W.MGX079
