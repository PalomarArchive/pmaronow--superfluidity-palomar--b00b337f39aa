module

public import SFLean.W.MGX078.ChartGeometry
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX078
open SFLean.Full.Defs SFLean.Full.Magnetic

def liftEquiv (N : ℕ) : Operators.Lift N ≃L[ℝ] Operators.Ambient N where
  toFun Y := WithLp.toLp 2 (fun d => Y d.1 d.2)
  invFun X := fun i c => X (i,c)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def openCube (N : ℕ) (M : Length) : Set (Operators.Ambient N) :=
  {X | ambientStart X ∈ interiorCube N M}

theorem isOpen_openCube (N : ℕ) (M : Length) : IsOpen (openCube N M) := by
  change IsOpen {X : Operators.Ambient N | ∀ i c, X (i,c) ∈ Ioo 0 M.val}
  simp only [setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun c =>
    isOpen_Ioo.preimage (by fun_prop)

theorem openCube_subset_cube (N : ℕ) (M : Length) : openCube N M ⊆ ambientCube N M :=
  fun _ hX i c => ⟨(hX i c).1.le, (hX i c).2⟩

theorem chartProject_add (N : ℕ) (M : Length) (X Y : Operators.Ambient N) :
    chartProject N M (X + Y) = chartProject N M X + chartProject N M Y := by
  ext i c
  exact map_add (QuotientAddGroup.mk' _) _ _

theorem chartProject_sub (N : ℕ) (M : Length) (X Y : Operators.Ambient N) :
    chartProject N M (X - Y) = chartProject N M X - chartProject N M Y := by
  ext i c
  exact map_sub (QuotientAddGroup.mk' _) _ _

theorem representative_local_translation (N : ℕ) (M : Length)
    {X : Operators.Ambient N} (hX : chartProject N M X ∈ cell N M) :
    (fun Y => chartRepresentative N M (chartProject N M Y)) =ᶠ[𝓝 X]
      (fun Y => Y + (chartRepresentative N M (chartProject N M X) - X)) := by
  let c := chartRepresentative N M (chartProject N M X) - X
  have hc : X + c = chartRepresentative N M (chartProject N M X) := by dsimp [c]; abel
  have hr : chartRepresentative N M (chartProject N M X) ∈ openCube N M := by
    change ambientStart (chartRepresentative N M (chartProject N M X)) ∈ interiorCube N M
    simpa only [chartRepresentative, ambientStart_startAmbient] using
      representative_interior hX
  have he : ∀ᶠ Y in 𝓝 X, Y + c ∈ openCube N M :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (by change openCube N M ∈ 𝓝 (X + c); rw [hc];
          exact (isOpen_openCube N M).mem_nhds hr)
  filter_upwards [he] with Y hY
  have hq : chartProject N M (Y + c) = chartProject N M Y := by
    rw [chartProject_add, chartProject_sub, chartProject_representative, sub_self, add_zero]
  exact (congrArg (chartRepresentative N M) hq).symm.trans
    (chartRepresentative_project N M (openCube_subset_cube N M hY))

theorem representative_local_identity (N : ℕ) (M : Length)
    {X : Operators.Ambient N} (hX : X ∈ openCube N M) :
    (fun Y => chartRepresentative N M (chartProject N M Y)) =ᶠ[𝓝 X] id := by
  filter_upwards [(isOpen_openCube N M).mem_nhds hX] with Y hY
  exact chartRepresentative_project N M (openCube_subset_cube N M hY)

def descend (N : ℕ) (M : Length) (f : Operators.Ambient N → ℂ) :
    Paths.Configuration N M → ℂ := fun X => f (chartRepresentative N M X)

theorem descend_support_subset (N : ℕ) (M : Length) (f : Operators.Ambient N → ℂ) :
    Function.support (descend N M f) ⊆ chartProject N M '' tsupport f := by
  intro X hX
  exact ⟨chartRepresentative N M X, subset_tsupport f hX,
    chartProject_representative N M X⟩

theorem descend_tsupport_subset (N : ℕ) (M : Length) {f : Operators.Ambient N → ℂ}
    (hf : HasCompactSupport f) :
    tsupport (descend N M f) ⊆ chartProject N M '' tsupport f :=
  closure_minimal (descend_support_subset N M f)
    (hf.isCompact.image (continuous_chartProject N M)).isClosed

theorem descend_compactSupport (N : ℕ) (M : Length) {f : Operators.Ambient N → ℂ}
    (hf : HasCompactSupport f) : HasCompactSupport (descend N M f) :=
  HasCompactSupport.of_support_subset_isCompact
    (hf.isCompact.image (continuous_chartProject N M)) (descend_support_subset N M f)

theorem descend_support_domain (p : Problem) {f : Operators.Ambient p.N → ℂ}
    (hf : HasCompactSupport f) (hs : tsupport f ⊆ euclideanDomain p) :
    tsupport (descend p.N p.M f) ⊆ p.domain := by
  intro X hX
  rcases descend_tsupport_subset p.N p.M hf hX with ⟨Y, hY, rfl⟩
  exact (hs hY).2

theorem descend_smooth (p : Problem) {f : Operators.Ambient p.N → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hcompact : HasCompactSupport f) (hs : tsupport f ⊆ euclideanDomain p) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Operators.Lift p.N => descend p.N p.M f (Operators.project p.N p.M Y)) := by
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y => descend p.N p.M f (chartProject p.N p.M Y)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro X
    by_cases hX : chartProject p.N p.M X ∈ chartProject p.N p.M '' tsupport f
    · rcases hX with ⟨Z, hZ, hZX⟩
      have hcell : chartProject p.N p.M X ∈ cell p.N p.M :=
        ⟨ambientStart Z, (hs hZ).1, hZX⟩
      exact (hf.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
        ((representative_local_translation p.N p.M hcell).fun_comp f)
    · have hn : chartProject p.N p.M X ∉ tsupport (descend p.N p.M f) :=
        fun h => hX (descend_tsupport_subset p.N p.M hcompact h)
      have he := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
        (continuous_chartProject p.N p.M).continuousAt
      exact contDiffAt_const.congr_of_eventuallyEq he
  exact hsm.comp (liftEquiv p.N).contDiff

theorem cell_coordinate_ne_zero {N : ℕ} {M : Length} {X : Paths.Configuration N M}
    (hX : X ∈ cell N M) (i : Fin N) (c : Fin 3) : X i c ≠ 0 := by
  have : Fact (0 < M.val) := ⟨M.property⟩
  rcases hX with ⟨Y, hY, rfl⟩
  intro he
  have hz : (0 : ℝ) ∈ Ico 0 (0 + M.val) := by simpa using M.property
  have hy : Y i c ∈ Ico 0 (0 + M.val) := by
    simpa only [zero_add] using Ioo_subset_Ico_self (hY i c)
  have he' : (Y i c : AddCircle M.val) = ((0 : ℝ) : AddCircle M.val) := by
    change (Y i c : AddCircle M.val) = 0 at he
    simpa only [AddCircle.coe_zero] using he
  exact (hY i c).1.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico hy hz).mp he')

theorem continuousOn_chartRepresentative (N : ℕ) (M : Length) :
    ContinuousOn (chartRepresentative N M) (cell N M) := by
  have : Fact (0 < M.val) := ⟨M.property⟩
  intro X hX
  apply ContinuousAt.continuousWithinAt
  apply (PiLp.continuous_toLp 2 _).continuousAt.comp
  apply continuousAt_pi.mpr
  intro d
  have hc1 : Continuous (fun Z : Paths.Configuration N M => Z d.1) := continuous_apply d.1
  have hc2 : Continuous (fun Z : Paths.Torus M => Z d.2) := continuous_apply d.2
  have hc : ContinuousAt (fun Z : Paths.Configuration N M => Z d.1 d.2) X :=
    (hc2.comp hc1).continuousAt
  exact continuousAt_subtype_val.comp
    (ContinuousAt.comp (f := fun Z : Paths.Configuration N M => Z d.1 d.2) (x := X)
      (AddCircle.continuousAt_equivIco M.val 0 (cell_coordinate_ne_zero hX d.1 d.2)) hc)

def ascend (p : Problem) (g : State p → ℂ) : Operators.Ambient p.N → ℂ :=
  (openCube p.N p.M).indicator (fun X => g (chartProject p.N p.M X))

theorem ascend_support_subset (p : Problem) (g : State p → ℂ) :
    Function.support (ascend p g) ⊆ chartRepresentative p.N p.M '' tsupport g := by
  intro X hX
  change ascend p g X ≠ 0 at hX
  have hi : X ∈ openCube p.N p.M := by
    by_contra hi
    exact hX (indicator_of_notMem hi _)
  have hg : g (chartProject p.N p.M X) ≠ 0 := by
    simpa only [ascend, indicator_of_mem hi] using hX
  exact ⟨chartProject p.N p.M X, subset_tsupport g hg,
    chartRepresentative_project p.N p.M (openCube_subset_cube p.N p.M hi)⟩

theorem ascend_image_compact (p : Problem) (hp : Valid p) {g : State p → ℂ}
    (hg : HasCompactSupport g) (hs : tsupport g ⊆ p.domain) :
    IsCompact (chartRepresentative p.N p.M '' tsupport g) :=
  hg.isCompact.image_of_continuousOn
    ((continuousOn_chartRepresentative p.N p.M).mono (hs.trans (domain_subset_cell p hp)))

theorem ascend_tsupport_subset (p : Problem) (hp : Valid p) {g : State p → ℂ}
    (hg : HasCompactSupport g) (hs : tsupport g ⊆ p.domain) :
    tsupport (ascend p g) ⊆ chartRepresentative p.N p.M '' tsupport g :=
  closure_minimal (ascend_support_subset p g) (ascend_image_compact p hp hg hs).isClosed

theorem ascend_support_domain (p : Problem) (hp : Valid p) {g : State p → ℂ}
    (hg : HasCompactSupport g) (hs : tsupport g ⊆ p.domain) :
    tsupport (ascend p g) ⊆ euclideanDomain p := by
  intro X hX
  rcases ascend_tsupport_subset p hp hg hs hX with ⟨Y, hY, rfl⟩
  exact chartRepresentative_mem p hp (hs hY)

theorem ascend_compactSupport (p : Problem) (hp : Valid p) {g : State p → ℂ}
    (hg : HasCompactSupport g) (hs : tsupport g ⊆ p.domain) :
    HasCompactSupport (ascend p g) :=
  HasCompactSupport.of_support_subset_isCompact (ascend_image_compact p hp hg hs)
    (ascend_support_subset p g)

theorem ascend_smooth (p : Problem) (hp : Valid p) {g : State p → ℂ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Operators.Lift p.N => g (Operators.project p.N p.M Y)))
    (hcompact : HasCompactSupport g) (hs : tsupport g ⊆ p.domain) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ascend p g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro X
  by_cases hi : X ∈ openCube p.N p.M
  · apply (hg.comp (liftEquiv p.N).symm.contDiff).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_openCube p.N p.M).mem_nhds hi] with Y hY
    exact indicator_of_mem hY _
  · have hn : X ∉ tsupport (ascend p g) :=
      fun h => hi (ascend_support_domain p hp hcompact hs h).1
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

theorem descend_ascend (p : Problem) (hp : Valid p) {g : State p → ℂ}
    (hs : tsupport g ⊆ p.domain) : descend p.N p.M (ascend p g) = g := by
  funext X
  unfold descend ascend
  by_cases hi : chartRepresentative p.N p.M X ∈ openCube p.N p.M
  · rw [indicator_of_mem hi, chartProject_representative]
  · have hz : g X = 0 := by
      by_contra hz
      exact hi (chartRepresentative_mem p hp (hs (subset_tsupport g hz))).1
    rw [indicator_of_notMem hi, hz]

end SFLean.Full.W.MGX078
