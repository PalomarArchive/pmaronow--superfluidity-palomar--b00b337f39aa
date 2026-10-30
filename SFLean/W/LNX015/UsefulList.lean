module

public import SFLean.W.LNX015.Cells
public import OAI.Analysis.HardSphere.Bridges.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.W.LNX015
open SFLean.Full.NCRI

/-- Uniform useful-list supply for the frozen Euclidean trial law. -/
theorem UsefulListStatement_holds : SFLean.Full.NCRI.UsefulListStatement := by
  intro s hs H hH
  rcases hs with ⟨hRanges, hThreshold⟩
  rcases hRanges with ⟨hα0, hell, hθ, hθell, hb, hCreg⟩
  have hAlo : 0 < s.alpha0/2 := by linarith
  have hA : 0 < 2*s.alpha0 := by linarith
  have hC : 64*(OAI.HardSphere.PathCutoff.meanCost+1) ≤ s.Creg := by
    rwa [←regularityThreshold_eq]
  obtain ⟨cG, MG, hcG, hMG, htail⟩ := OAI.HardSphere.Wiener.wiener_norm_gaussian_tail
  have htail' (R : ℝ) (hR : 0 ≤ R) :
      OAI.HardSphere.Wiener.wiener {β | R ≤ ‖β‖} ≤
        ENNReal.ofReal MG.toReal * ENNReal.ofReal (Real.exp (-cG*R^2)) := by
    rw [ENNReal.ofReal_toReal hMG.ne]
    exact htail R hR
  obtain ⟨t₀, ht₀, hsupply⟩ := physical_useful_list_general hell hb.1 hA hH hC
  refine ⟨min 1 t₀, ⟨lt_min zero_lt_one ht₀, min_le_left _ _⟩, ?_⟩
  intro t ht
  have htp : 0 < t := ht.1
  obtain ⟨D₁, hD₁, hsupply⟩ := hsupply t ht.1 (ht.2.trans (min_le_right _ _))
    (t/(s.alpha0/2)^2+1) MG.toReal cG (t/(2*s.alpha0)^2)
    ENNReal.toReal_nonneg hcG (div_pos htp (sq_pos_of_pos hA)) htail'
  obtain ⟨D₂, hgeom⟩ := eventually_atTop.1
    (OAI.HardSphere.Bridge.source_trial_geometry hA hb.1 ht.1)
  refine ⟨max 3 (max D₁ D₂), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro D hD α hα N v x hJ hreg I hel hm
  have hDD₁ : D₁ ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans hD)
  have hDD₂ : D₂ ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans hD)
  have hDp : 0 < D := by linarith [hD₁.trans hDD₁]
  have hαp : 0 < α := hAlo.trans_le hα.1
  have hr : 0 < α/D := by positivity
  rcases hgeom D hDD₂ α hαp hα.2 with
    ⟨hDone, hn, hr1, hsmall, hτ, hnscale, hw0, hw1, hwindow, hlarge,
      hdrift, hdrift', hwin, hrelax, hiso⟩
  have hmesh : 0 < meshCount D α t := by unfold meshCount; omega
  let w : Time := ⟨D⁻¹/t, hw0, hw1⟩
  have hwtime : t*(w : ℝ) = D⁻¹ := by dsimp [w]; field_simp [htp.ne']
  have hhalf : OAI.HardSphere.Wiener.prefixTime OAI.HardSphere.Bridge.midpointTime w =
      clampTime (D⁻¹/(2*t)) := by
    apply Subtype.ext
    have h0 : 0 ≤ D⁻¹/(2*t) := by positivity
    have h1 : D⁻¹/(2*t) ≤ 1 := by
      have hh : D⁻¹ ≤ t := (div_le_one ht.1).mp hw1
      exact (div_le_one (by positivity)).mpr (by linarith)
    change (1/2 : ℝ)*(D⁻¹/t) = min 1 (max 0 (D⁻¹/(2*t)))
    rw [max_eq_right h0, min_eq_right h1]
    ring
  have hDa : D*(α/D) = α := by field_simp
  have hnbounds := OAI.HardSphere.Bridge.sourceHalf_bounds
    (A := s.alpha0/2) (B := 2*s.alpha0) htp hr hDone hAlo
    (by rw [hDa]; exact hα.1) (by rw [hDa]; exact hα.2)
  let label : Fin I.card → Fin N := I.orderEmbOfFin rfl
  have hinj : Function.Injective label := (I.orderEmbOfFin rfl).injective
  have hlabel (i : Fin I.card) : label i ∈ I := I.orderEmbOfFin_mem rfl i
  have he (i : Fin I.card) : eligible s D α t v x (label i) := hel _ (hlabel i)
  have hsub : I ⊆ visitors v x := by
    intro i hi
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, ⟨0, ((hel i hi).2.2.2.2 0).trans (by norm_num)⟩⟩
  have hmH : (I.card : ℝ) ≤ H*D :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hJ
  let L : Length := ⟨100+8*(‖x‖+‖center v‖+|D^(1/12 : ℝ)*(α/D)|+|closeScale s D/8|),
    by positivity⟩
  have hL : 50 < L.val := by
    dsimp [L]
    linarith [norm_nonneg x, norm_nonneg (center v),
      abs_nonneg (D^(1/12 : ℝ)*(α/D)), abs_nonneg (closeScale s D/8)]
  have hR : D^(1/12 : ℝ)*(α/D) < L.val/2 := by
    dsimp [L]
    linarith [norm_nonneg x, norm_nonneg (center v),
      abs_nonneg (D^(1/12 : ℝ)*(α/D)), abs_nonneg (closeScale s D/8),
      le_abs_self (D^(1/12 : ℝ)*(α/D))]
  have hS : closeScale s D/8 < L.val/2 := by
    dsimp [L]
    linarith [norm_nonneg x, norm_nonneg (center v),
      abs_nonneg (D^(1/12 : ℝ)*(α/D)), abs_nonneg (closeScale s D/8),
      le_abs_self (closeScale s D/8)]
  have hxcoord (u : Time) (i : Fin N) (c : Fin 3) : |x u i c| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (x u i) c).trans
      ((norm_le_pi_norm (x u) i).trans (ContinuousMap.norm_coe_le_norm x u))
  have hvcoord (c : Fin 3) : |center v c| ≤ ‖center v‖ := PiLp.norm_apply_le (center v) c
  have hpair (u : Time) (i j : Fin N) :
      OAI.HardSphere.torusDistance L (OAI.HardSphere.Bridge.projectPoint L (toPoint (x u i)))
        (OAI.HardSphere.Bridge.projectPoint L (toPoint (x u j))) = dist (x u i) (x u j) := by
    apply projected_dist_eq
    intro c
    have hh := (abs_sub (x u i c) (x u j c)).trans (add_le_add (hxcoord u i c) (hxcoord u j c))
    dsimp [L]
    linarith [norm_nonneg x, norm_nonneg (center v),
      abs_nonneg (D^(1/12 : ℝ)*(α/D)), abs_nonneg (closeScale s D/8)]
  have hcenter (u : Time) (i : Fin N) :
      OAI.HardSphere.torusDistance L (OAI.HardSphere.Bridge.projectPoint L (toPoint (x u i)))
        (OAI.HardSphere.Bridge.projectPoint L (toPoint (center v))) = dist (x u i) (center v) := by
    apply projected_dist_eq
    intro c
    have hh := (abs_sub (x u i c) (center v c)).trans (add_le_add (hxcoord u i c) (hvcoord c))
    dsimp [L]
    linarith [norm_nonneg x, norm_nonneg (center v),
      abs_nonneg (D^(1/12 : ℝ)*(α/D)), abs_nonneg (closeScale s D/8)]
  let Y := fun i : Fin I.card => toPoint (x 0 (label i))
  let Z := fun i : Fin I.card => toPoint (x 1 (label i))
  let B := fun j : Fin 7 => pointCell (targetCells v j)
  let ω := fun j : Fin N => projectPath L (particle x j)
  have hY (i : Fin I.card) : ‖Y i-toPoint (center v)‖ ≤ 3 :=
    pointCell_near v v (Or.inl rfl) _ (mem_pointCell (he i).1)
  have hZ (i : Fin I.card) : ‖Z i-toPoint (center v)‖ ≤ 3 := by
    have hh := norm_toPoint_le (x 1 (label i)-center v)
    exact hh.trans (by simpa only [dist_eq_norm] using (he i).2.1)
  have hs0 : 0 ≤ closeScale s D := by
    exact mul_nonneg hb.1.le (Real.rpow_nonneg hDp.le _)
  have hsepY (i j : Fin I.card) (hij : i ≠ j) :
      closeScale s D ^ 2 ≤ OAI.HardSphere.GaussianPacking.square (Y i-Y j) := by
    dsimp [Y]
    rw [square_toPoint_sub]
    apply pow_le_pow_left₀ hs0
    exact ((he i).2.2.1 (label j) (fun hh => hij (hinj hh.symm))).1.le
  have hsepZ (i j : Fin I.card) (hij : i ≠ j) :
      closeScale s D ^ 2 ≤ OAI.HardSphere.GaussianPacking.square (Z i-Z j) := by
    dsimp [Z]
    rw [square_toPoint_sub]
    apply pow_le_pow_left₀ hs0
    exact ((he i).2.2.1 (label j) (fun hh => hij (hinj hh.symm))).2.le
  have hregular (j : Fin N) (hj : j ∈ visitors v x) :
      OAI.HardSphere.PathCutoff.Regular (⌈t/(α/D)^2⌉₊+⌈t/(α/D)^2⌉₊) (α/D)
        (D^(1/12 : ℝ)) s.Creg (OAI.HardSphere.Wiener.prefixTime OAI.HardSphere.Bridge.midpointTime w)
        (closeScale s D/8) (ω j) := by
    have hh := (regular_iff_projected s D α t L hmesh hr hR hS (particle x j)).mp
      (hreg j (Finset.mem_filter.mp hj).2)
    simpa only [meshCount, two_mul, hhalf, ω] using hh
  have hisoY (j : Fin N) (_ : j ∈ visitors v x) (i : Fin I.card) (hji : j ≠ label i) :
      α/D+2*(closeScale s D/8) < OAI.HardSphere.torusDistance L
        (OAI.HardSphere.Bridge.projectPoint L (Y i)) (ω j 0 0) := by
    change α/D+2*(closeScale s D/8) < OAI.HardSphere.torusDistance L
      (OAI.HardSphere.Bridge.projectPoint L (toPoint (x 0 (label i))))
      (OAI.HardSphere.Bridge.projectPoint L (toPoint (x 0 j)))
    rw [hpair]
    exact hiso.trans ((he i).2.2.1 j hji).1
  have hisoZ (j : Fin N) (_ : j ∈ visitors v x) (i : Fin I.card) (hji : j ≠ label i) :
      α/D+2*(closeScale s D/8) < OAI.HardSphere.torusDistance L
        (OAI.HardSphere.Bridge.projectPoint L (Z i)) (ω j 1 0) := by
    change α/D+2*(closeScale s D/8) < OAI.HardSphere.torusDistance L
      (OAI.HardSphere.Bridge.projectPoint L (toPoint (x 1 (label i))))
      (OAI.HardSphere.Bridge.projectPoint L (toPoint (x 1 j)))
    rw [hpair]
    exact hiso.trans ((he i).2.2.1 j hji).2
  have hfar (j : Fin N) (hj : j ∉ visitors v x) (u : Time) :
      12 < OAI.HardSphere.torusDistance L (ω j u 0)
        (OAI.HardSphere.Bridge.projectPoint L (toPoint (center v))) := by
    change 12 < OAI.HardSphere.torusDistance L
      (OAI.HardSphere.Bridge.projectPoint L (toPoint (x u j)))
      (OAI.HardSphere.Bridge.projectPoint L (toPoint (center v)))
    rw [hcenter]
    exact lt_of_not_ge (fun hh => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hh⟩⟩))
  have hBad := hsupply D α hDD₁ hαp hα.2 L N I.card _ hn hL hm hmH
    Y Z (toPoint (center v)) ω label (visitors v x) w B hJ
    hnbounds.1 hnbounds.2 hr1 hsmall hτ hnscale hwtime hwindow hlarge hdrift hdrift'
    (by simpa only [w] using hwin) hrelax hY hZ hsepY hsepZ hregular hisoY hisoZ hfar
    (fun j => pointCell_measurable _) (fun j => pointCell_mass _) (fun j u hu =>
      pointCell_near v _ ((target_iff_enumerated _ _).mpr ⟨j, rfl⟩) u hu)
  let Good := fun i : Fin I.card => OAI.HardSphere.Bridge.StrongExcept ⌈t/(α/D)^2⌉₊
    t (α/D) (D^(1/12 : ℝ)) s.Creg (closeScale s D/8) w (Y i) (Z i)
    (toPoint (center v)) ω (label i) B
  change ((Finset.univ.filter (fun i => ¬Good i)).card : ℝ) ≤ (I.card : ℝ)/10 at hBad
  have hGoodSub : (Finset.univ.filter Good).image label ⊆ I.filter (useful s D α t v x) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨hlabel k,
      donor_useful_implies_useful s D α t L hL hmesh hr hR hS w hhalf v x (label k)
        (Finset.mem_filter.mp hk).2⟩
  have hGoodNat := Finset.card_le_card hGoodSub
  rw [Finset.card_image_of_injective _ hinj] at hGoodNat
  have hGoodReal := Nat.cast_le (α := ℝ).mpr hGoodNat
  have hsplit : (Finset.univ.filter Good).card + (Finset.univ.filter (fun i => ¬Good i)).card =
      I.card := by simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) Good
  have hsplitReal : ((Finset.univ.filter Good).card : ℝ) +
      ((Finset.univ.filter (fun i => ¬Good i)).card : ℝ) = (I.card : ℝ) := by exact_mod_cast hsplit
  linarith

end SFLean.Full.W.LNX015
