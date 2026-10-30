module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Analytic
public import SFLean.W.F2LTO026.Fibers

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local
open SFLean.Full.W.F2LTO026 (extendMatching extendMatching_apply extendMatching_bijOn)

theorem insertion_at (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready)
    (E : Exposed d.parameters) (hE : attained d.parameters E) :
    SFLean.Surgery.H3at (SFLean.Full.Routes.surgeryGeom 0) (localRows d E)
      (localFiber d.parameters E) (comparison d).ηglob := by
  let p := d.parameters
  have hs := d.standing hd
  have ht := SFLean.Full.W.LNX035.TablesStatement_holds p hs E hE
  have hD0 : d.choices.D0 ≤ D p := le_trans hd.1.1.2.1 hd.2.2.2.2.2.2.2.1
  have hins := (hd.1.2.1.2.2 p hs rfl rfl hD0).2
  intro τ i hx T hi ω hω
  let σ := extendMatching τ
  have hσ (k : ↥(rowSet p E)) : σ k.val = (τ k).val := extendMatching_apply τ k
  have hbij : Set.BijOn σ (rows p E) (slots p E) := by
    have hh : Set.BijOn σ (rowSet p E) (slotSet p E) := extendMatching_bijOn τ
    rwa [rowSet_attained p E hE, slotSet_attained p E hE] at hh
  let A := T.image (fun k => k.val)
  have hA : A ⊆ rows p E \ {i.val} := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_sdiff.mpr ⟨(rowSet_attained p E hE) ▸ j.property, ?_⟩
    simp only [Finset.mem_singleton]
    intro he
    exact hi ((Subtype.ext he : j = i) ▸ hj)
  let w : Row p → Path := fun k => if hk : k ∈ rowSet p E then ω ⟨k,hk⟩ else 0
  have hw (k : ↥(rowSet p E)) : w k.val = ω k := dite_eq_left k.property
  have hperm : ∀ k ∈ A, w k ∈ permitted p E k (σ k) := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    rw [hσ,hw]
    exact hω j hj
  have hlow : ENNReal.ofReal (lowerRowMass p.t.val) ≤ rowKernel p E i.val (σ i.val) univ := by
    rw [hσ]
    exact (crossed_mass_at hLocal d hs E hE i (τ i) hx).1
  have hbound := hins E ht.1 ht.2 σ hbij i.val
    ((rowSet_attained p E hE) ▸ i.property) hlow A hA w hperm
  rw [hσ] at hbound
  let B : Set Path := {z | ∀ k ∈ T, pass p E i.val k.val z (ω k)}
  have hprod (z : Path) :
      (∏ k ∈ A, {z' | pass p E i.val k z' (w k)}.indicator (1 : Path → ℝ≥0∞) z) =
        B.indicator 1 z := by
    have hiff : (∀ k ∈ A, pass p E i.val k z (w k)) ↔ z ∈ B := by
      constructor
      · intro h k hk
        have hh := h k.val (Finset.mem_image.mpr ⟨k,hk,rfl⟩)
        rwa [hw] at hh
      · intro h k hk
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
        rw [hw]
        exact h j hj
    simp only [Set.indicator_apply, Pi.one_apply, Set.mem_setOf_eq, Finset.prod_boole, hiff]
  have hb : ENNReal.ofReal (1-247^3*p.groups*p.perCell*d.choices.Ct*D p ^ (-(1/4) : ℝ)) *
      rowKernel p E i.val (τ i).val univ ≤ rowKernel p E i.val (τ i).val B := by
    apply hbound.trans
    calc
      _ = ∫⁻ z, B.indicator 1 z ∂rowKernel p E i.val (τ i).val := lintegral_congr hprod
      _ ≤ _ := lintegral_indicator_one_le B
  have hCt : 0 < d.choices.Ct := hd.1.1.1.1.2.2.2.2.2.2.1
  have hD : 0 ≤ D p := by have hh := hs.2.2.2.2.1; linarith
  have hx0 : 0 ≤ (247^3 : ℝ)*p.groups*p.perCell*d.choices.Ct*D p ^ (-(1/4) : ℝ) :=
    by positivity
  have hcoef : ENNReal.ofReal (1-247^3*p.groups*p.perCell*d.choices.Ct*D p ^ (-(1/4) : ℝ)) =
      ((1-(comparison d).ηglob : ℝ≥0) : ℝ≥0∞) := by
    change (Real.toNNReal (1-247^3*p.groups*p.perCell*d.choices.Ct*D p ^ (-(1/4) : ℝ)) : ℝ≥0∞) =
      ((1-Real.toNNReal ((247^3 : ℝ)*p.groups*p.perCell*d.choices.Ct*
        D p ^ (-(1/4) : ℝ)) : ℝ≥0) : ℝ≥0∞)
    rw [NNReal.sub_def, Real.coe_toNNReal _ hx0]
    rfl
  rw [hcoef] at hb
  exact hb

def InsertionAt (d : Context) (B : Bundle d) : Prop :=
  ∀ᵐ E ∂(base d B.data).ν, SFLean.Surgery.H3at B.data.seed.geom
    (B.data.seed.rows E) (B.data.seed.fiber E) (comparison d).ηglob

theorem insertion : InsertionStatement F := by
  intro hLocal d hd
  change InsertionAt d (bundle d)
  apply (congrArg (InsertionAt d) (bundle_ready d hd)).mpr
  change ∀ᵐ E ∂(seed d (d.standing hd) (stateEquiv d.parameters (d.standing hd))).ν,
    SFLean.Surgery.H3at (SFLean.Full.Routes.surgeryGeom 0) (localRows d E)
      (localFiber d.parameters E) (comparison d).ηglob
  rw [seed_marginal]
  exact (exposed_attained hLocal d hd).mono (fun E hE => insertion_at hLocal d hd E hE)

end SFLean.Full.Contrib.CC01.Model.Concrete
