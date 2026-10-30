module

public import SFLean.W.HFKA02.Carrier

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK13S

open SFLean.Full.Contrib.BHYP
open SFLean.Full.W.HFKA02

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def modulus (G : Set (Euclidean ι)) (hG : IsOpen G) (f : Space ι G) : Space ι G :=
  ⟨((Lp.memLp (f : EuclideanL2 ι)).norm.ofReal :
      MemLp (fun x => (‖(f : EuclideanL2 ι) x‖ : ℂ)) 2 (euclideanLaw ι)).toLp _, by
    apply (space_eq_supported hG).ge
    filter_upwards [((Lp.memLp (f : EuclideanL2 ι)).norm.ofReal :
        MemLp (fun x => (‖(f : EuclideanL2 ι) x‖ : ℂ)) 2 (euclideanLaw ι)).coeFn_toLp,
      space_supported hG f] with x hx hs
    intro hout
    exact hx.trans (by rw [hs hout]; simp)⟩

theorem modulus_ae (G : Set (Euclidean ι)) (hG : IsOpen G) (f : Space ι G) :
    (modulus G hG f : EuclideanL2 ι) =ᵐ[euclideanLaw ι]
      (fun x => (‖(f : EuclideanL2 ι) x‖ : ℂ)) :=
  ((Lp.memLp (f : EuclideanL2 ι)).norm.ofReal :
    MemLp (fun x => (‖(f : EuclideanL2 ι) x‖ : ℂ)) 2 (euclideanLaw ι)).coeFn_toLp

theorem modulus_norm (G : Set (Euclidean ι)) (hG : IsOpen G) (f : Space ι G) :
    ‖modulus G hG f‖ = ‖f‖ := by
  change ‖(modulus G hG f : EuclideanL2 ι)‖ = ‖(f : EuclideanL2 ι)‖
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [modulus_ae G hG f] with x hx
  simp [hx]

end SFLean.Full.W.UFK13S
