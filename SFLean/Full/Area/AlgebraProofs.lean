module

public import SFLean.Full.Area.AlgebraNodes

@[expose] public section

/-! Elementary proofs and the reference-point assembly. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace SFLean.Full.Area
open SFLean.Full.Defs.Paths

theorem midpoint_cross : MidpointCrossStatement := by
  intro P M Q a
  ext i
  fin_cases i <;>
    simp [cross3, crossProduct, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply] <;> ring

theorem mesh_endpoints : MeshEndpointsStatement := by
  intro m
  constructor
  · apply Subtype.ext
    simp [meshTime, zeroTime]
  · apply Subtype.ext
    simp [meshTime, oneTime, Nat.cast_pow]

theorem dyadic_polygon : DyadicPolygonStatement := by
  intro m a x
  unfold singleLeftSum polygonSum dyadicPolygon
  simp only [Fin.val_castSucc, Fin.val_succ]
  congr 1
  exact (Fin.sum_univ_eq_sum_range
    (fun k => cross3 (x (meshTime m k)-a)
      (x (meshTime m (k+1))-x (meshTime m k))) (2^m)).symm

theorem singleArea_tendsto {a : R3} {x : Path} (h : converges a x) :
    Tendsto (fun m => singleLeftSum m a x) atTop (𝓝 (singleArea a x)) := by
  classical
  change ∃ v, Tendsto (fun m => singleLeftSum m a x) atTop (𝓝 v) at h
  simpa only [singleArea, ite_eq_left h] using Classical.epsilon_spec h

theorem singleArea_eq_of_tendsto {a v : R3} {x : Path}
    (h : Tendsto (fun m => singleLeftSum m a x) atTop (𝓝 v)) : singleArea a x = v :=
  tendsto_nhds_unique (singleArea_tendsto ⟨v, h⟩) h

theorem dyadic_reference (hpoly : PolygonReferenceStatement)
    (hdyad : DyadicPolygonStatement) : DyadicReferenceStatement := by
  intro m a b x
  rw [hdyad, hdyad]
  simpa only [dyadicPolygon, Fin.val_last, Fin.val_zero, (mesh_endpoints m).1,
    (mesh_endpoints m).2] using hpoly (2^m) (dyadicPolygon m x) a b

theorem limit_reference : LimitReferenceStatement := by
  intro h a b x
  have transfer (a b : R3) (hx : converges a x) : converges b x := by
    obtain ⟨v, hv⟩ := hx
    refine ⟨v + (1/2 : ℝ) • cross3 (a-b) (x oneTime-x zeroTime), ?_⟩
    rw [show (fun m => singleLeftSum m b x) =
      (fun m => singleLeftSum m a x + (1/2 : ℝ) • cross3 (a-b) (x oneTime-x zeroTime))
      from funext (fun m => h m a b x)]
    exact hv.add_const _
  refine ⟨⟨transfer b a, transfer a b⟩, ?_⟩
  intro hx
  apply singleArea_eq_of_tendsto
  rw [show (fun m => singleLeftSum m b x) =
    (fun m => singleLeftSum m a x + (1/2 : ℝ) • cross3 (a-b) (x oneTime-x zeroTime))
    from funext (fun m => h m a b x)]
  exact (singleArea_tendsto hx).add_const _

theorem cross3_zero_right (v : R3) : cross3 v 0 = 0 := by
  ext i
  fin_cases i <;> simp [cross3, crossProduct]

theorem assemble_algebra (hpoly : PolygonReferenceStatement) (hdyad : DyadicPolygonStatement)
    (hsim : PolygonSimilarityStatement) (hrot : PolygonRotationStatement)
    (hrev : PolygonReversalStatement) (hdtrans : DyadicTransformStatement)
    (hltrans : LimitTransformsStatement) (hctrans : ConvergenceTransformsStatement) : AlgebraPackageStatement := by
  have href := limit_reference (dyadic_reference hpoly hdyad)
  obtain ⟨hs, hr, hv⟩ := hltrans hdtrans hsim hrot hrev hdyad
  obtain ⟨hsc, hrc, hvc⟩ := hctrans hdtrans hsim hrot hrev hdyad
  refine ⟨fun a b x => (href a b x).1, fun a b x => (href a b x).2, hs, hr, hv, ?_, hsc, hrc, hvc⟩
  intro a b x hx hclosed
  simpa only [hclosed, sub_self, cross3_zero_right, smul_zero, add_zero] using (href a b x).2 hx

end SFLean.Full.Area
