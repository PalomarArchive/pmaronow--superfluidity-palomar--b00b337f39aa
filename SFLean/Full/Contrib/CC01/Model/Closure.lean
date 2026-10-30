module

public import SFLean.Full.Contrib.CC01.Model.Assembly
public import SFLean.Full.Contrib.CC01.Model.Raw

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.CC01.Model

/-- The local physical laws discharge projection, normalization, disintegration and cuts. -/
theorem container_model_bridge (F : Family) (C : Coordinates F)
    (hCoordinate : CoordinateStatement F C)
    (hBorel : BorelCodingStatement F) (hRows : RowCodingStatement F)
    (hFiber : FiberBorelStatement F) (hRaw : RawMatchingStatement F C)
    (hGeom : CellGeometryStatement F)
    (hDistant : DistantCheckStatement F) (hCross : CrossedMassStatement F)
    (hInsert : InsertionStatement F) (hOpponent : OpponentStatement F)
    (hSingle : SingleVulnerableStatement F) (hPair : PairVulnerableStatement F)
    (hRoute : RouteCodingStatement F) (hReject : RouteRejectionStatement F)
    (hMoment : RouteMomentStatement F) (hMove : MoveProjectionStatement F)
    (hSupport : MoveSupportStatement F) (hRouteArea : RouteAreaStatement F)
    (hRowKernel : RowKernelStatement F) (hRowRate : RowRateStatement F)
    (s : SFLean.Full.NCRI.Spatial) : SFLean.Full.NCRI.ContainerModelBridgeStatement s :=
  model_bridge_from_fields F (coordinate_projection F C hCoordinate) hBorel hRows hFiber
    (matching_from_raw F C hCoordinate hBorel hRows hRaw).1
    (matching_from_raw F C hCoordinate hBorel hRows hRaw).2 (coordinate_markov F C hCoordinate)
    (coordinate_disintegration F C hCoordinate hBorel).1
    (coordinate_disintegration F C hCoordinate hBorel).2 hGeom hDistant hCross hInsert hOpponent
    hSingle hPair hRoute hReject hMoment (coordinate_cuts F C hCoordinate hBorel)
    hMove hSupport hRouteArea hRowKernel hRowRate s

theorem model_family (F : Family) (C : Coordinates F)
    (hCoordinate : CoordinateStatement F C)
    (hBorel : BorelCodingStatement F) (hRows : RowCodingStatement F)
    (hFiber : FiberBorelStatement F) (hRaw : RawMatchingStatement F C)
    (hGeom : CellGeometryStatement F)
    (hDistant : DistantCheckStatement F) (hCross : CrossedMassStatement F)
    (hInsert : InsertionStatement F) (hOpponent : OpponentStatement F)
    (hSingle : SingleVulnerableStatement F) (hPair : PairVulnerableStatement F)
    (hRoute : RouteCodingStatement F) (hReject : RouteRejectionStatement F)
    (hMoment : RouteMomentStatement F) (hMove : MoveProjectionStatement F)
    (hSupport : MoveSupportStatement F) (hRouteArea : RouteAreaStatement F)
    (hRowKernel : RowKernelStatement F) (hRowRate : RowRateStatement F) :
    SFLean.Full.Contrib.CC01.NCRI.ModelFamilyStatement := by
  intro s _ _
  exact container_model_bridge F C hCoordinate hBorel hRows hFiber hRaw hGeom
    hDistant hCross hInsert hOpponent hSingle hPair hRoute hReject hMoment
    hMove hSupport hRouteArea hRowKernel hRowRate
    (SFLean.Full.Contrib.CC01.NCRI.spatial s)

end SFLean.Full.Contrib.CC01.Model
