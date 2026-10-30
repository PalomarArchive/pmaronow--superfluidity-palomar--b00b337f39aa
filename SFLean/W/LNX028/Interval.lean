module

public import SFLean.W.LNX028.Mesh

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.LNX028

open SFLean.Full.NCRI
open SFLean.Full.NCRI.Local
open OAI.HardSphere.Bridge (meshRemainder)

theorem normalized_interval_bound (p : Parameters) (hp : standing p) (y x : R3)
    (z : Path)
    (hz : ∀ k ∈ Finset.range (halfMesh p), oscillation p z k ≤ D p^(1/12 : ℝ))
    (q : ℕ) (hq : q < halfMesh p) (hq0 : 0 < q) :
    bridgeLaw (delta p) y x
      {w | (halfMinus p y w ∧ halfPlus p x w) ∧ collidesOn p z w (window p q)} ≤
      ENNReal.ofReal (OAI.HardSphere.Bridge.hitConstant*r p^3*(1+D p^(1/12 : ℝ))^3*
        (1+1/(((q : ℝ)*p.t.val/halfMesh p)*Real.sqrt ((q : ℝ)*p.t.val/halfMesh p)))) := by
  let a := OAI.HardSphere.PathCutoff.meshTime (meshIndex p q hq) 0
  let b := meshRemainder (meshIndex p q hq)
  let c : Time → (Fin 3 → ℝ) := fun u =>
    fun j => z (OAI.HardSphere.Wiener.suffixTime a u) j
  have ha0 : 0 < a.val := by
    rw [show a.val = (q : ℝ)/(2*(halfMesh p : ℝ)) from mesh_start_val p q hq]
    exact div_pos (by exact_mod_cast hq0) (by exact_mod_cast Nat.mul_pos (by norm_num) (mesh_pos p hp))
  have hD : 0 ≤ D p := by
    have h := hp.2.2.2.2.1
    linarith
  rw [bridgeLaw_apply]
  have hsub : euclideanLeg (delta p) y x ⁻¹'
      {w | (halfMinus p y w ∧ halfPlus p x w) ∧ collidesOn p z w (window p q)} ⊆
      OAI.HardSphere.Bridge.segmentHit (delta p).val (fun j => y j) (fun j => x j)
        a b c (r p) 60 := by
    rintro β ⟨⟨hm, hplus⟩, s, hs, hhit⟩
    have hleft := hm.2.1 a (mesh_early p q hq)
    have hend := (SFLean.Full.NCRI.Local.half_range p y x
      (euclideanLeg (delta p) y x β) hm hplus).1
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (euclideanLeg (delta p) y x β a) (euclideanLeg (delta p) y x β 0)
      (euclideanLeg (delta p) y x β 1)
    have hdist : ‖euclideanLeg (delta p) y x β a-x‖ ≤ 60 := by
      rw [hplus.1] at htri
      rw [norm_sub_rev (euclideanLeg (delta p) y x β 1)] at hend
      rw [hplus.1] at hend
      linarith
    refine ⟨(coordinate_sub_norm_le _ _).trans hdist, ?_⟩
    obtain ⟨u, hu, he⟩ := window_suffix_rep p q hq s hs
    refine ⟨u, hu, ?_⟩
    change ‖(fun j => euclideanLeg (delta p) y x β
      (OAI.HardSphere.Wiener.suffixTime a u) j) - c u‖ ≤ r p
    change ‖(fun j => euclideanLeg (delta p) y x β
      (OAI.HardSphere.Wiener.suffixTime a u) j) -
      (fun j => z (OAI.HardSphere.Wiener.suffixTime a u) j)‖ ≤ r p
    rw [he]
    apply (coordinate_sub_norm_le _ _).trans
    simpa only [dist_eq_norm, norm_sub_rev] using hhit
  apply (measure_mono hsub).trans
  have hbnd := OAI.HardSphere.Bridge.early_segment_bound (fun j => y j) (fun j => x j) a b c
    (delta p).property (radius_pos p hp) (by norm_num)
    (Real.rpow_nonneg hD _) ha0 (mesh_early p q hq)
    (obstacle_increment p hp q hq z hz) (mesh_drift p hp q hq) (mesh_scale p hp q hq)
  convert hbnd using 1
  have he : (delta p).val*a.val = (q : ℝ)*p.t.val/halfMesh p := by
    rw [show a.val = (q : ℝ)/(2*(halfMesh p : ℝ)) from mesh_start_val p q hq]
    dsimp [delta]
    ring
  rw [he]

end SFLean.Full.W.LNX028
