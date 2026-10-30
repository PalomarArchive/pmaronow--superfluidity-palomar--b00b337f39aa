module

public import SFLean.Statements.Skeleton.Hypotheses

@[expose] public section

noncomputable section
open MeasureTheory Real
namespace SFLean.Skeleton

/-- Definition 7.5 (`def:surgery-move`): exact named construction and its explicit
outgoing-mass and completion identities, only under matching and route hypotheses. -/
def SurgeryConstructionStatement (W : World) : Prop :=
  ∀ (sc : Spatial) (d : Domain) (q : ScaledParams) (o : Observable)
      (scale mst : ℕ) (rc : RouteConstants) (zm zp ηglob η1 p px : ℝ),
    let S := W.slab sc d q
    StandardBorelSpace (S.routes o).Skeleton →
    S.H14 q.m q.M mst zm zp ηglob η1 p px →
    H5 (S.routes o) S.active scale rc →
      S.ConstructedSurgery o q.m mst

/-- Theorem 7.14 (`thm:surgery`), selected radius-123 specialization with the generic
scale licensed after Definition 7.2. The kernel must be the construction of Definition 7.5.
The construction and every transition-dependent conclusion use the mst in H14.
H5 explicitly uses the nonnegative Cch correction identified in review; Step3
supplies it by the printed positive formula. The fiber equality has no extra fiberwise scale bound. -/
def ThmSurgeryStatement (W : World) : Prop :=
  ∀ (sc : Spatial) (d : Domain) (q : ScaledParams) (o : Observable)
      (scale mst : ℕ) (rc : RouteConstants) (zm zp ηglob η₁ p px lam εmax crec : ℝ),
    let S := W.slab sc d q
    S.ConstructedSurgery o q.m mst → StandardBorelSpace (S.routes o).Skeleton →
    S.H14 q.m q.M mst zm zp ηglob η₁ p px →
    H5 (S.routes o) S.active scale rc → 1 ≤ lam → (q.M : ℝ) ≤ lam * mst →
    0 < εmax → εmax ≤ rc.κ / 4 → log 4 + rc.Cch * εmax ≤ crec →
    p ≤ min rc.p0 (rc.penv (2 * crec)) → px ≤ rc.penv rc.crossExponent →
    C1 ((2 * zp / zm) ^ 3) lam / mst + 8 * (4 * Cint * η₁) ≤ εmax →
    8 * (4 * Cint * η₁) ≤ rc.theta → rc.K0 ≤ scale → 0 < scale →
      S.Regular o mst ∧
      S.chiSq S.μ (S.Q o mst) ≤ ENNReal.ofReal
        (rc.Cstar εmax crec / ((q.m : ℝ) * scale) +
          (1 - 1 / (q.m : ℝ)) * rc.Ccross * (4 * Cint * η₁) / scale) ∧
      (∀ a ∈ Finset.Icc 1 q.m, 1 - rc.Cacc * p ≤ S.acceptance o mst S.μ a) ∧
      1 - rc.Cacc * p ≤ S.totalAcceptance o mst S.μ ∧ S.preserves o mst ∧
      S.chiSq S.μ (S.Q o mst) = ∫⁻ E, S.chiSq (S.μE E) (S.Q o mst) ∂S.ν

end SFLean.Skeleton
