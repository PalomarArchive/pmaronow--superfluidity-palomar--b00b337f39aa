module

public import SFLean.W.RESID404.Descent
public import SFLean.W.SLW022.StartSupport

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace SFLean.Full.W.RESID404
open SFLean.Full.Defs.Paths
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.RESID311

theorem cube_bounded (N : ℕ) (L : Length) : Bornology.IsBounded (fundamentalCube N L) := by
  apply Bornology.IsBounded.subset (Bornology.IsBounded.pi
    (fun _ : Fin N => Metric.isBounded_closedBall (x := (0 : R3)) (r := 3 * L.val)))
  intro X hX
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Metric.mem_closedBall, dist_zero_right]
  intro i
  rw [EuclideanSpace.norm_eq]
  have hc : ∀ c, (X i c)^2 ≤ L.val^2 := by
    intro c
    nlinarith [(hX i c).1, (hX i c).2, L.property]
  apply (Real.sqrt_le_left (mul_nonneg (by norm_num) L.property.le)).2
  calc
    ∑ c : Fin 3, ‖X i c‖ ^ 2 ≤ ∑ c : Fin 3, L.val^2 :=
      Finset.sum_le_sum (fun c _ => by simpa [Real.norm_eq_abs, sq_abs] using hc c)
    _ ≤ (3 * L.val)^2 := by simp; nlinarith [sq_nonneg L.val]

def representativeTest (N : ℕ) (L : Length) (g : Flat N L → ℂ) : Start N → ℂ :=
  (fundamentalCube N L).indicator (fun x => g (project N L x))

theorem representativeTest_rep (N : ℕ) (L : Length) (g : Flat N L → ℂ) (x : Flat N L) :
    representativeTest N L g (Contrib.RESID311.representative N L x) = g x := by
  rw [representativeTest, indicator_of_mem, RESID311.project_representative]
  exact SLW022.representative_mem_cube N L ((WSFK.flatten N L).symm x)

theorem representativeTest_lift (a : Contrib.CMM.Application) (L : Length)
    (hgeo : a.q.geometry = .torus L) (g : Flat a.q.N L → ℂ) :
    (fun y : Start a.q.N => representativeTest a.q.N L g
      (fun i => (pathCharts a).project (y i))) =
    (fun y => g (Contrib.BHYP.periodicProject (Direction a.q.N) L y)) ∘
      (WSFK01.regroup a.q.N).symm := by
  funext y
  change representativeTest a.q.N L g (fun i => Thermal.Slab.canonical a.q.geometry (y i)) = _
  rw [hgeo]
  change representativeTest a.q.N L g
    (Contrib.RESID311.representative a.q.N L (project a.q.N L y)) = _
  rw [representativeTest_rep]
  rfl

theorem representativeTest_support (N : ℕ) (L : Length) (g : Flat N L → ℂ) :
    tsupport (representativeTest N L g) ⊆ project N L ⁻¹' tsupport g := by
  apply closure_minimal _ ((isClosed_tsupport g).preimage (project_continuous N L))
  intro x hx
  apply subset_tsupport g
  intro hz
  apply hx
  simp [representativeTest, hz]

theorem representativeTest_compact (N : ℕ) (L : Length) (g : Flat N L → ℂ) :
    HasCompactSupport (representativeTest N L g) := by
  apply (cube_bounded N L).isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
  apply closure_mono
  intro x hx
  by_contra hn
  exact hx (indicator_of_notMem hn _)

theorem RepresentativeStatement_holds : Contrib.RESID404.RepresentativeStatement := by
  intro a ha L hgeo σ g hgs hgc hsup
  let f := representativeTest a.q.N L g
  have hlift := representativeTest_lift a L hgeo g
  have hfs : ContDiff ℝ ∞ (fun y : Start a.q.N => f (fun i => (pathCharts a).project (y i))) := by
    rw [hlift]
    exact hgs.comp (WSFK01.regroup a.q.N).symm.contDiff
  have hfsup : tsupport f ⊆ colorAllowed a.geometry σ := by
    intro x hx
    have hx' := representativeTest_support a.q.N L g hx
    exact (project_allowed a L hgeo σ x).mp (hsup hx')
  have hder (p : Direction a.q.N) (x : Flat a.q.N L) :
      liftedDerivative (pathCharts a) f p (Contrib.RESID311.representative a.q.N L x) =
        Contrib.BHYP.periodicDerivative (Direction a.q.N) L g p x := by
    have h := (DescentStatement_holds a ha L hgeo σ f hfs
      (representativeTest_compact a.q.N L g) hfsup)
    obtain ⟨g', _, _, _, heq, hder, _⟩ := h
    have he : g' = g := by
      funext y
      rw [heq]
      exact representativeTest_rep a.q.N L g y
    rw [he] at hder
    exact (hder p x).symm
  exact ⟨f, hfs, representativeTest_compact a.q.N L g, hfsup,
    representativeTest_rep a.q.N L g, hder⟩

end SFLean.Full.W.RESID404
