module

public import SFLean.W.LTX082.Diameters

@[expose] public section

noncomputable section
open Set
open scoped BigOperators
namespace SFLean.Full.W.LTX082
open Defs.Paths

def localParams (p : Torus.SlabParams) (H : ℝ) : ThermalLocal.Parameters :=
  ⟨Torus.D p, p.α, p.t.val, p.sc.b0, p.sc.Creg, p.sc.ℓ, p.sc.θ0, H⟩

theorem cellCenter_eq (p : Torus.SlabParams) (v : Torus.Cell p) :
    project (Torus.side p) (Torus.cellCenter p v) =
      ThermalLocal.cellCenter (Torus.side p) v := rfl

theorem inCell_iff (p : Torus.SlabParams) (hK : 1 ≤ (Torus.side p).val)
    (v : Torus.Cell p) (x : Torus (Torus.side p)) :
    Torus.inCell p v x ↔ x ∈ ThermalLocal.cell (Torus.side p)
      (ThermalLocal.cellCenter (Torus.side p) v) := by
  let : Fact (0 < (Torus.side p).val) := ⟨(Torus.side p).property⟩
  constructor
  · intro hx c
    obtain ⟨u,hu,he⟩ := hx c
    have hu' : u ∈ Ico (-((Torus.side p).val)/2)
        (-((Torus.side p).val)/2+(Torus.side p).val) := by
      constructor <;> linarith [hu.1,hu.2]
    have he' : x c - ((v c : ℝ) : AddCircle (Torus.side p).val) =
        (u : AddCircle (Torus.side p).val) := by
      rw [he, AddCircle.coe_add]
      abel
    change ((AddCircle.equivIco (Torus.side p).val (-((Torus.side p).val)/2))
      (x c - ((v c : ℝ) : AddCircle (Torus.side p).val))).val ∈ Ico (-1/2:ℝ) (1/2)
    rw [he', AddCircle.equivIco_coe_of_mem hu']
    simpa only [neg_div] using hu
  · intro hx c
    let u := (AddCircle.equivIco (Torus.side p).val (-((Torus.side p).val)/2)
      (x c - ((v c : ℝ) : AddCircle (Torus.side p).val))).val
    refine ⟨u,?_,?_⟩
    · simpa only [neg_div, u, ThermalLocal.cellCenter] using hx c
    have he : (u : AddCircle (Torus.side p).val) =
        x c - ((v c : ℝ) : AddCircle (Torus.side p).val) := AddCircle.coe_equivIco
    rw [AddCircle.coe_add, he]
    abel

theorem meshCount_eq (p : Torus.SlabParams) (H : ℝ) :
    ThermalLocal.meshCount (localParams p H) = 2*Torus.mt p := by
  dsimp [ThermalLocal.meshCount, ThermalLocal.halfMesh, ThermalLocal.radius,
    localParams, Torus.mt, Torus.r]
  omega

theorem regular_iff (p : Torus.SlabParams) (H : ℝ) (hD : 0 < Torus.D p)
    (ω : Torus.RowPath p) :
    Torus.regular p ω ↔ ThermalLocal.regular (Torus.side p) (localParams p H) ω := by
  have hfirst : Torus.diameterOn p ω (Torus.firstWindow p) =
      ThermalLocal.liftedDiameter (Torus.side p) zeroTime
        (ThermalLocal.endpointTime (localParams p H)) ω := by
    rw [firstWindow_eq p hD]
    apply diameterOn_interval
    exact (ThermalLocal.clampTime _).property.1
  have hlast : Torus.diameterOn p ω (Torus.lastWindow p) =
      ThermalLocal.liftedDiameter (Torus.side p)
        (ThermalLocal.reverse (ThermalLocal.endpointTime (localParams p H))) oneTime ω := by
    rw [lastWindow_eq p hD]
    apply diameterOn_interval
    exact (ThermalLocal.reverse _).property.2
  have hosc (j : Fin (ThermalLocal.meshCount (localParams p H))) :
      ThermalLocal.meshOscillation (Torus.side p) (localParams p H) ω j =
      Torus.oscillation p ω j.val := by
    have hdiam := diameterOn_mesh p ω (Fin.cast (meshCount_eq p H) j)
    have he : ThermalLocal.meshLift (Fin.cast (meshCount_eq p H) j) (Torus.lift p ω) =
        ThermalLocal.meshLift j (Torus.lift p ω) := by
      apply ContinuousMap.ext
      intro s
      change Torus.lift p ω (ThermalLocal.meshTime (Fin.cast (meshCount_eq p H) j) s) =
        Torus.lift p ω (ThermalLocal.meshTime j s)
      apply congrArg (Torus.lift p ω)
      apply Subtype.ext
      simp [ThermalLocal.meshTime, meshCount_eq]
    rw [he] at hdiam
    exact congrArg (fun d => d/Torus.r p) hdiam.symm
  unfold ThermalLocal.regular
  simp_rw [hosc]
  simp only [Torus.regular, ← hfirst, ← hlast]
  rw [Fin.sum_univ_eq_sum_range (fun k => (1+Torus.oscillation p ω k)^3)]
  simp only [Fin.forall_iff]
  rw [meshCount_eq]
  simp only [ThermalLocal.oscillationBound,
    ThermalLocal.endpointScale, ThermalLocal.closeScale, localParams,
    Nat.cast_mul, Nat.cast_ofNat, ← div_eq_inv_mul, Finset.mem_range, Torus.s0]

end SFLean.Full.W.LTX082
