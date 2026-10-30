module

public import SFLean.Full.NCRI.AreaInputs
public import SFLean.Full.Area.AlgebraProofs
public import SFLean.Full.Area.MomentProofs
public import SFLean.W.ARW004.Polygon
public import SFLean.W.ARW011.BridgeChordMoments
public import SFLean.W.ARW012.BridgeIncrementMoments
public import SFLean.W.ARW013.Orthogonality
public import SFLean.W.ARW014.FiniteCovariance
public import SFLean.W.ARW015.MomentLimit
public import SFLean.W.PATH001.AreaMidpoint
public import SFLean.W.PATH002.AreaIncrementBound
public import SFLean.W.PATH003.AreaConvergence
public import SFLean.W.PATH007.AreaBorel
public import SFLean.W.PATH007.AreaIncrement

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.LNX002
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem bridge_exact_moments : BridgeExactMomentsStatement :=
  ARW015.BridgeMomentLimitStatement_holds
    PATH007.AreaBorelStatement_holds
    PATH001.AreaMidpointStatement_holds
    PATH007.AreaIncrementIdentityStatement_holds
    PATH002.AreaIncrementBoundStatement_holds
    PATH003.AreaConvergenceStatement_holds
    ARW011.BridgeChordMomentsStatement_holds
    ARW012.BridgeIncrementMomentsStatement_holds
    ARW013.BridgeIncrementOrthogonalityStatement_holds
    ARW014.BridgeFiniteCovarianceStatement_holds

theorem bridge_paper_moments : PaperBridgeMomentsStatement :=
  bridge_coordinate_projection bridge_exact_moments

theorem bridge_exact_moment : SFLean.Full.NCRI.BridgeExactMomentStatement := by
  intro t X d
  have hprob := PATH002.singleBridge_probability t X (X+d)
  let := hprob
  obtain ⟨hm, hs, hmean, heq⟩ := bridge_paper_moments t X d
  exact ⟨hprob, hm, hm.integrable (by norm_num), hs, hmean, heq⟩

theorem BridgeL1Statement_holds : SFLean.Full.NCRI.BridgeL1Statement := by
  have h := bridge_l1_transfer OAIBridge.euclidean_endpoint heat_density_bound
    probability_cauchy bridge_paper_moments
  simpa only [SFLean.Full.NCRI.BridgeL1Statement, PaperBridgeL1Statement,
    SFLean.Full.NCRI.bridgeArea, SFLean.Full.NCRI.bridgeMeasure,
    SFLean.Full.NCRI.bridgeLaw, SFLean.Full.NCRI.bridgeMoment,
    unnormalizedBridge, neg_div, Real.rpow_eq_pow] using h

theorem BridgeReferenceStatement_holds : SFLean.Full.NCRI.BridgeReferenceStatement := by
  intro t y z a
  have hconv := (PATH003.AreaConvergenceStatement_holds
    PATH007.AreaBorelStatement_holds
    PATH001.AreaMidpointStatement_holds
    PATH007.AreaIncrementIdentityStatement_holds
    PATH002.AreaIncrementBoundStatement_holds t y z y).1
  have hdyad := dyadic_reference ARW004.PolygonReferenceStatement_holds dyadic_polygon
  filter_upwards [hconv, PATH002.singleBridge_endpoints t y z] with x hx he
  have href := (limit_reference hdyad y a x).2 ⟨singleArea y x, hx⟩
  change singleArea a x 2 = _
  rw [href, he.1, he.2]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_comm _ _

end SFLean.Full.W.LNX002
