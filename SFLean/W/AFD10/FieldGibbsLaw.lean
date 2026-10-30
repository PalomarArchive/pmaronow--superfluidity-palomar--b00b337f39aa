module

public import SFLean.W.AFD10.Spectral
public import SFLean.W.AFD10.Vacuum

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD10
open SFLean.Full SFLean.Full.Contrib SFLean.Full.Contrib.AFD
open SFLean.Full.Thermal.Energy

theorem fieldPartition_integral (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ) :
    Thermal.Slab.fieldPartition (SUPT.native q) J W =
      ∫⁻ X, loopWeight q J W X ∂Thermal.Slab.positionLaw (SUPT.native q).geometry J := by
  unfold loopWeight Thermal.Slab.fieldPartition
  rw [lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero])]

theorem FieldGibbsLawStatement_holds : SFLean.Full.Contrib.AFD.FieldGibbsLawStatement := by
  intro hconfig hrows hconv hfk _htr q hp d hd hv hs _hg J hJN hne W hW
  have hW' : boundedField (fieldOnCell W) :=
    ⟨(AFD.fieldOnCell_small q W hW).1, 1, zero_le_one,
      (AFD.fieldOnCell_small q W hW).2⟩
  by_cases hJ : J = 0
  · subst J
    rw [gibbs_vacuum_law (energy q) d (fieldOnCell W) (hv _ hW').2.1,
      (hconfig q 0).map_eq, slab_vacuum_law]
  · have hJpos : 0 < J := Nat.pos_of_ne_zero hJ
    have hloop := loop_diagonal hconv hrows hfk q hp d hd hs J hJpos hJN hne W hW
    have hz := hs J hne (fieldOnCell W) hW'
    have hZ : Thermal.Slab.fieldPartition (SUPT.native q) J W =
        partition (energy q) J (fieldOnCell W) := by
      calc
        _ = ∫⁻ X, loopWeight q J W X
            ∂Thermal.Slab.positionLaw (SUPT.native q).geometry J :=
          fieldPartition_integral q J W
        _ = ∫⁻ X, loopWeight q J W (configEquiv J X)
            ∂configLaw (energy q).geometry J :=
          MeasurePreserving.lintegral_map_equiv _ (configEquiv J) (hconfig q J)
        _ = ∫⁻ X, diagonal (energy q) d J (fieldOnCell W) X
            ∂configLaw (energy q).geometry J := lintegral_congr_ae hloop
        _ = _ := diagonal_integral (energy q) d hd J hJpos hne _ hW'
    have hlaw : positionLaw (gibbs (energy q) d J (fieldOnCell W)) =
        (configLaw (energy q).geometry J).withDensity (fun X =>
          (Thermal.Slab.fieldPartition (SUPT.native q) J W)⁻¹ *
            loopWeight q J W (configEquiv J X)) := by
      apply withDensity_congr_ae
      filter_upwards [hloop] with X hX
      rw [gibbs_density (energy q) d J hJpos _ hz X, hZ, hX]
    rw [hlaw, map_withDensity_equiv (configEquiv J) _ (fun X =>
      (Thermal.Slab.fieldPartition (SUPT.native q) J W)⁻¹ * loopWeight q J W X),
      (hconfig q J).map_eq]
    simp only [Thermal.Slab.fieldEquilibrium, loopWeight, mul_assoc]

end SFLean.Full.W.AFD10
