module

public import SFLean.Full.Contrib.CC01.Model.Route.Moment
public import SFLean.Full.Contrib.CC01.Model.Assembly

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.CC01.Model.Route
open SFLean.Full.NCRI

theorem routing_of_extension (he : AreaMomentExtensionStatement)
    (hLocal : Local.PackageStatement) (hArea : AreaRouteDictionaryStatement)
    (d : Context) (hd : d.ready) :
    SFLean.SkeletonB.H5 (base d (Concrete.F d))
      (surgeryConstants d.choices.toRouteChoice) d.H :=
  routing Concrete.F Concrete.borel_coding route_coding route_rejection
    (route_moment_of_extension he) hLocal hArea d hd

end SFLean.Full.Contrib.CC01.Model.Route
