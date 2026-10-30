module

public import SFLean.Full.Torus.ScaledAssembly
public import SFLean.W.RTW073.Canonical

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.F2LTO020

theorem winding_router_positive {K : ℕ} (B : Set (SFLean.Full.Routes.Cell K))
    (ω : SFLean.Full.Routes.WindingSeed K) (γ : List (SFLean.Full.Routes.Cell K))
    (h : SFLean.Full.Routes.windingRouter K B ω = some γ) :
    (1 : ℤ) ≤ SFLean.Full.Routes.homology γ 0 := by
  unfold SFLean.Full.Routes.windingRouter at h
  split_ifs at h with hpass
  · unfold SFLean.Full.Routes.selectWinding at h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    have hpos : 0 < SFLean.Full.Routes.homology d 0 := by
      simpa only [decide_eq_true_eq] using List.find?_some hd
    unfold SFLean.Full.Routes.canonical
    rw [SFLean.Full.W.RTW073.homology_rotate]
    omega
theorem cycle_increment_lower_bound
    (hcycle : SFLean.Full.Torus.CyclicWindingStatement)
    (p : SFLean.Full.Torus.SlabParams) (hp : SFLean.Full.Torus.standing p)
    (z z' : SFLean.Full.Torus.Marked p) (I : List (SFLean.Full.Torus.Row p))
    (hmove : SFLean.Full.Torus.cycleMove p z z' I)
    (B : Set (SFLean.Full.Routes.Cell p.K.val))
    (ω : SFLean.Full.Routes.WindingSeed p.K.val)
    (hroute : SFLean.Full.Routes.windingRouter p.K.val B ω =
      some ((I.map (fun i => SFLean.Full.Torus.anchor p
        (SFLean.Full.Torus.expose p z) i)).map (SFLean.Full.Torus.routeCell p))) :
    (1 : ℝ) ≤ SFLean.Full.Torus.phi p z' - SFLean.Full.Torus.phi p z := by
  have hpos := winding_router_positive B ω _ hroute
  have hreal : (1 : ℝ) ≤
      (SFLean.Full.Routes.homology
        ((I.map (fun i => SFLean.Full.Torus.anchor p
          (SFLean.Full.Torus.expose p z) i)).map (SFLean.Full.Torus.routeCell p)) 0 : ℝ) := by
    exact_mod_cast hpos
  have heq := congrArg (fun v : SFLean.Full.Defs.Paths.R3 => v 0)
    (hcycle p hp z z' I hmove)
  change SFLean.Full.Torus.phi p z' - SFLean.Full.Torus.phi p z = _ at heq
  exact heq.symm ▸ hreal

theorem winding_router_canonical {K : ℕ} (B : Set (SFLean.Full.Routes.Cell K))
    (ω : SFLean.Full.Routes.WindingSeed K) (γ : List (SFLean.Full.Routes.Cell K))
    (h : SFLean.Full.Routes.windingRouter K B ω = some γ) :
    SFLean.Full.Routes.canonical γ = γ := by
  unfold SFLean.Full.Routes.windingRouter at h
  split_ifs at h
  unfold SFLean.Full.Routes.selectWinding at h
  obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact SFLean.Full.W.RTW073.canonical_idempotent d

end SFLean.Full.W.F2LTO020
