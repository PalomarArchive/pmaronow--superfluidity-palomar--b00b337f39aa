module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Insertion
public import SFLean.Full.Contrib.CC01.Model.Concrete.Vulnerable
public import SFLean.Full.Contrib.CC01.Model.Closure
public import SFLean.Full.Contrib.CC01.Model.Concrete.RowFacts

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.CC01.Model

/-- The remaining obligations concern the fixed, constructed container family. -/
theorem model_family_of_obligations
    (hSingle : SingleVulnerableStatement Concrete.F)
    (hRoute : RouteCodingStatement Concrete.F)
    (hReject : RouteRejectionStatement Concrete.F)
    (hMoment : RouteMomentStatement Concrete.F)
    (hMove : MoveProjectionStatement Concrete.F)
    (hSupport : MoveSupportStatement Concrete.F)
    (hRouteArea : RouteAreaStatement Concrete.F)
    (hRows : Concrete.RowBoundsStatement)
    (hRowRate : RowRateStatement Concrete.F) :
    SFLean.Full.Contrib.CC01.NCRI.ModelFamilyStatement :=
  model_family Concrete.F Concrete.C Concrete.coordinate Concrete.borel_coding
    Concrete.row_coding Concrete.fiber_borel Concrete.raw_matching Concrete.cell_geometry
    Concrete.distant_check Concrete.crossed_mass Concrete.insertion Concrete.opponent
    hSingle Concrete.pair_vulnerable hRoute hReject hMoment hMove hSupport hRouteArea
    (Concrete.row_kernel_of_bounds hRows) hRowRate

end SFLean.Full.Contrib.CC01.Model
