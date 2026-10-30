module

public import SFLean.Full.Routes.EnvironmentNodes
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators Classical Topology
namespace SFLean.Full.Routes

theorem softContact_nonneg {K : ℕ} (Rc : ℕ) (P Q : List (Cell K)) :
    0 ≤ softContact Rc P Q := by
  unfold softContact
  split
  · exact le_rfl
  · apply List.sum_nonneg
    intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact (Real.exp_pos _).le

theorem zeta_nonneg (Rc : ℕ) (p c : ℝ) (hq : qvalue Rc p c ≤ Real.exp (-2)) :
    0 ≤ zeta Rc p c := by
  have hq1 : qvalue Rc p c < 1 := hq.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hs : Real.sqrt (qvalue Rc p c) < 1 :=
    (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr (by simpa using hq1)
  unfold zeta
  exact div_nonneg (by positivity) (sub_pos.mpr hs).le

theorem environmentAssembly : EnvironmentAssemblyStatement := by
  intro he hd hp ha K Rc P Q ν p c hK hRc hP hQ hPl hQl hν hpn hcn hr hq
  have hact := ha K Rc P Q p c hK hRc (by simpa using hPl.ne') (by simpa using hQl.ne') hpn hcn hq
  calc
    _ ≤ ∫⁻ V, (∑' fs : Finset (Finset (Cell K)),
        if (∀ F ∈ fs, admissible Rc P Q F) ∧
            (fs : Set (Finset (Cell K))).Pairwise (fun F G => Disjoint F G) ∧
            fs.biUnion id ⊆ V then
          ∏ F ∈ fs, ENNReal.ofReal (Real.exp (c*F.card)) else 0) ∂ν :=
      lintegral_mono (fun V => he K Rc P Q V c hK hRc hcn)
    _ ≤ ∑' fs : Finset (Finset (Cell K)),
        ∏ F ∈ fs, ENNReal.ofReal (activity Rc P Q p c F) := hd K Rc P Q ν p c hν hpn hcn hr
    _ ≤ ENNReal.ofReal (Real.exp (∑' F, activity Rc P Q p c F)) := hp K Rc P Q p c hpn hcn hact.1
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hact.2)

theorem zetaLimit : ZetaLimitStatement := by
  intro Rc hRc c hc
  have hq : ContinuousAt (fun p : ℝ => qvalue Rc p c) 0 := by
    unfold qvalue
    fun_prop
  have hs := Real.continuous_sqrt.continuousAt.comp hq
  have hnum : ContinuousAt (fun p : ℝ =>
      Real.exp 1*(2*(Rc:ℝ)+1)^3 * Real.sqrt (qvalue Rc p c)) 0 :=
    continuousAt_const.mul hs
  have hden : ContinuousAt (fun p : ℝ => 1-Real.sqrt (qvalue Rc p c)) 0 :=
    continuousAt_const.sub hs
  have h := hnum.div hden (by simp [qvalue])
  have ht : Tendsto (fun p : ℝ => zeta Rc p c) (𝓝 0) (𝓝 0) := by
    convert h.tendsto using 1
    · funext p
      rfl
    · simp [qvalue]
  exact ht.mono_left nhdsWithin_le_nhds

theorem testFuture_mono {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : TestData Ω} {a b : ℝ} (h : testFuture μ T a) (hab : a ≤ b) : testFuture μ T b := by
  have lift : ∀ X, adaptedBounds μ T.horizon T.past X a →
      adaptedBounds μ T.horizon T.past X b := by
    intro X ⟨hμ,ha,hm,hsub,hx,hf⟩
    refine ⟨hμ,ha.trans hab,hm,hsub,hx,?_⟩
    intro u hu
    exact (hf u hu).mono (fun _ hw => hw.trans hab)
  exact ⟨lift _ h.1,lift _ h.2⟩

theorem testFirst_mono {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : TestData Ω} {a b : ℝ} (h : testFirst μ T a) (hab : a ≤ b) : testFirst μ T b :=
  ⟨h.1,h.2.1,h.2.2.1.trans hab,h.2.2.2.trans hab⟩

theorem testDominance_mono {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : TestData Ω} {J S : Ω → ℝ} {A A' B : ℝ}
    (h : testDominance T J S A) (hf : testFuture μ T B) (ha : A ≤ A') :
    testDominance T J S A' := by
  intro ω
  constructor
  · exact (h ω).1.trans (mul_le_mul_of_nonneg_right ha (Finset.sum_nonneg
      (fun u hu => ((hf.1).2.2.2.2.1 u (by simpa using Finset.mem_range.mp hu)).2 ω |>.1)))
  · exact (h ω).2.trans (mul_le_mul_of_nonneg_right ha (Finset.sum_nonneg
      (fun u hu => ((hf.2).2.2.2.2.1 u (by simpa using Finset.mem_range.mp hu)).2 ω |>.1)))

theorem nominalAssembly : NominalAssemblyStatement := by
  intro he ht hseed hstat hwd had hwf haf hwr har R Rc hRc
  obtain ⟨Aw,hAw,hwA⟩ := hwd R Rc hRc
  obtain ⟨Aa,hAa,haA⟩ := had R Rc hRc
  obtain ⟨Bw,hBw,hwB⟩ := hwf R Rc hRc
  obtain ⟨Ba,hBa,haB⟩ := haf R Rc hRc
  obtain ⟨Cw,hCw,hwC⟩ := hwr R Rc hRc
  obtain ⟨Ca,hCa,haC⟩ := har R Rc hRc
  obtain ⟨κ,hκ,D,hD,hbound⟩ := ht he (max Aw Aa) (max Bw Ba) (max Cw Ca)
    (hAw.trans_le (le_max_left _ _)) (hBw.trans (le_max_left _ _)) (hCw.trans (le_max_left _ _))
  refine ⟨κ,hκ,κ,hκ,D,hD,?_,?_⟩
  · intro K hK
    have hscale : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    exact hbound _ _ _ _ _ _ (hstat.1 K R Rc hK).1 (hstat.1 K R Rc hK).2.1 hscale
      (testDominance_mono (hwA K hK) (hwB K hK) (le_max_left _ _))
      (testFuture_mono (hwB K hK) (le_max_left _ _))
      (testFirst_mono (hwC K hK) (div_le_div_of_nonneg_right (le_max_left _ _) hscale.le))
  · intro H hH x
    have hscale : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    exact hbound _ _ _ _ _ _ (hstat.2 H R Rc hH x).1 (hstat.2 H R Rc hH x).2.1 hscale
      (testDominance_mono (haA H hH x) (haB H hH x) (le_max_right _ _))
      (testFuture_mono (haB H hH x) (le_max_right _ _))
      (testFirst_mono (haC H hH x) (div_le_div_of_nonneg_right (le_max_right _ _) hscale.le))

theorem windingOutputAssembly : WindingOutputAssemblyStatement := by
  intro hd hs hsel hdep K hK ω
  have facts : ∀ B γ, windingRouter K B ω = some γ →
      isRoute γ ∧ cells γ ⊆ Bᶜ ∧ 1 ≤ homology γ 0 ∧
      ∀ z ∈ γ, z ∈ winding K ω ∨ ∃ C ∈ metComponents B (winding K ω),
        ∃ D : Set Vertex, isComponent 1 (project K ⁻¹' C) D ∧ z ∈ project K '' shell D := by
    intro B γ h
    unfold windingRouter at h
    split at h
    · rename_i hp
      have hh := hd K hK B ω hp
      obtain ⟨δ,hδ,hvalid,hsub,hhom⟩ := hsel K (by omega) _ hh.1 (by simpa using hh.2.1 0)
      have heq : δ = γ := Option.some.inj (hδ.symm.trans h)
      subst δ
      exact ⟨hvalid,hsub.trans hh.2.2,hhom,fun z hz => hs K hK B ω hp z (hsub hz)⟩
    · cases h
  exact ⟨⟨fun B γ h => (facts B γ h).1,(hdep K hK ω).1,(hdep K hK ω).2⟩,
    fun B γ h => (facts B γ h).2⟩

theorem areaOutputAssembly : AreaOutputAssemblyStatement := by
  intro hd hs hsel hdep H hH x ω
  have hn : 256 ≤ H/64 := by norm_num at hH; omega
  have facts : ∀ B γ, areaRouter H x B ω = some γ →
      isRoute γ ∧ cells γ ⊆ Bᶜ ∧ γ.length ≤ 124*(H/64) ∧ (H/64:ℕ)^2/(250:ℝ) ≤ area γ ∧
      (∀ z ∈ γ, z ∈ polygon H x ω ∨ ∃ C ∈ metComponents B (polygon H x ω), z ∈ shell C) ∧
      cells γ ⊆ near (Nat.sqrt (H/64)+1) (cells (polygon H x ω)) ∧
      near (Nat.sqrt (H/64)+1) (cells (polygon H x ω)) ⊆ cube H x := by
    intro B γ h
    unfold areaRouter at h
    split at h
    · rename_i hp
      have hh := hd H hH x B ω hp
      obtain ⟨δ,hδ,hvalid,hsub,hlen,harea⟩ := hsel (H/64) hn _ hh.1 hh.2.2.1 hh.2.2.2
      have heq : δ = γ := Option.some.inj (hδ.symm.trans h)
      subst δ
      have hsup := hs H hH x B ω hp
      exact ⟨hvalid,hsub.trans hh.2.1,hlen,harea,
        (fun z hz => hsup.1 z (hsub hz)),hsub.trans hsup.2.1,hsup.2.2⟩
    · cases h
  exact ⟨⟨fun B γ h => (facts B γ h).1,(hdep H hH x ω).1,(hdep H hH x ω).2⟩,
    fun B γ h => (facts B γ h).2⟩

theorem polygon_length_pos (H : ℕ) (x : Vertex) (ω : AreaSeed H)
    (h : areaGeometry H x ω) : 0 < (polygon H x ω).length := by
  have hm := h.2.2.2.1 0
  by_contra hn
  have hz : polygon H x ω = [] := List.eq_nil_of_length_eq_zero (by omega)
  simpa [hz] using hm

set_option maxHeartbeats 1000000 in
theorem finalAssembly : FinalAssemblyStatement := by
  letI : (K : ℕ) → MeasurableSpace (List (Cell K)) := fun _ => ⊤
  intro he ht hcs hseed hg hstat R Rc κ ξ C p c ε h
  rcases h with ⟨hRc,hκ,hξ,hC,hm,hp,hc,hε,hεκ,hq,hζ⟩
  constructor
  · intro K hK ν hν hr
    have hprob : IsProbabilityMeasure ((windingLaw K).prod (windingLaw K)) := by
      letI := (hseed.1 K hK).1
      infer_instance
    have hscale : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hgeom : ∀ z : WindingSeed K × WindingSeed K,
        closed (winding K z.1) ∧ closed (winding K z.2) ∧
          0 < (winding K z.1).length ∧ 0 < (winding K z.2).length := by
      intro z
      have h1 := hg.1 K hK z.1
      have h2 := hg.1 K hK z.2
      have hlen1 := h1.2.1
      have hlen2 := h2.2.1
      exact ⟨h1.1,h2.1,by omega,by omega⟩
    have hmP : Measurable (fun z : WindingSeed K × WindingSeed K => winding K z.1) :=
      (hseed.1 K hK).2.2.comp measurable_fst
    have hmQ : Measurable (fun z : WindingSeed K × WindingSeed K => winding K z.2) :=
      (hseed.1 K hK).2.2.comp measurable_snd
    exact (ht he (WindingSeed K × WindingSeed K) ((windingLaw K).prod (windingLaw K))
      K R Rc (fun z => winding K z.1) (fun z => winding K z.2) ν p c ε
      (Or.inr (by omega)) hRc hprob hν hmP hmQ hgeom hp hc hε hr hq).trans
      (hcs (WindingSeed K × WindingSeed K) ((windingLaw K).prod (windingLaw K))
        (fun z => encounter R (winding K z.1) (winding K z.2))
        (fun z => softContact Rc (winding K z.1) (winding K z.2))
        κ ξ C K ε (zeta Rc p c) hprob (hstat.1 K R Rc hK).1
        (hstat.1 K R Rc hK).2.1 (fun z => ⟨Nat.cast_nonneg _,softContact_nonneg _ _ _⟩)
        hκ.1 hξ.1 hC hscale hε (zeta_nonneg Rc p c hq) hεκ hζ (hm.1 K hK))
  · intro H hH x ν hν hr
    have hprob : IsProbabilityMeasure ((areaLaw H).prod (areaLaw H)) := by
      letI := (hseed.2 H hH).1
      infer_instance
    have hscale : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    have hgeom : ∀ z : AreaSeed H × AreaSeed H,
        closed (polygon H x z.1) ∧ closed (polygon H x z.2) ∧
          0 < (polygon H x z.1).length ∧ 0 < (polygon H x z.2).length := by
      intro z
      exact ⟨(hg.2 H hH x z.1).1,(hg.2 H hH x z.2).1,
        polygon_length_pos _ _ _ (hg.2 H hH x z.1),polygon_length_pos _ _ _ (hg.2 H hH x z.2)⟩
    have hmP : Measurable (fun z : AreaSeed H × AreaSeed H => polygon H x z.1) :=
      ((hseed.2 H hH).2.2 x).comp measurable_fst
    have hmQ : Measurable (fun z : AreaSeed H × AreaSeed H => polygon H x z.2) :=
      ((hseed.2 H hH).2.2 x).comp measurable_snd
    exact (ht he (AreaSeed H × AreaSeed H) ((areaLaw H).prod (areaLaw H))
      0 R Rc (fun z => polygon H x z.1) (fun z => polygon H x z.2) ν p c ε
      (Or.inl rfl) hRc hprob hν hmP hmQ hgeom hp hc hε hr hq).trans
      (hcs (AreaSeed H × AreaSeed H) ((areaLaw H).prod (areaLaw H))
        (fun z => encounter R (polygon H x z.1) (polygon H x z.2))
        (fun z => softContact Rc (polygon H x z.1) (polygon H x z.2))
        κ ξ C H ε (zeta Rc p c) hprob (hstat.2 H R Rc hH x).1
        (hstat.2 H R Rc hH x).2.1 (fun z => ⟨Nat.cast_nonneg _,softContact_nonneg _ _ _⟩)
        hκ.1 hξ.1 hC hscale hε (zeta_nonneg Rc p c hq) hεκ hζ (hm.2 H hH x))

end SFLean.Full.Routes
