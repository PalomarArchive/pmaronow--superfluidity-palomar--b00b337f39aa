module

public import SFLean.Full.Torus.ScaledAssembly

@[expose] public section

/-! Ceiling rescaling with the closed temperature endpoint, P:4008–4028. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.Torus
open SFLean.Full.Defs.Paths

theorem choice_constants_positive (c : Choices) (hc : ChoiceBounds c) : 0 < c0 c ∧ 0 < c1 c := by
  have hα : 0 < c.sc.α0 := by linarith [hc.1.1.2.1.1]
  have hD : 0 < c.Dmin := by linarith [hc.2.2.1]
  have hC : 0 < Csharp c.toGroupChoice := hc.2.2.2.2.2.1
  have ht : 0 < c.t.val := c.t.property
  dsimp [c0,c1]
  constructor <;> positivity

theorem choice_dilution_gap (c : Choices) (hc : ChoiceBounds c) : 2*c0 c < c.sc.α0^3 := by
  have hα : 0 < c.sc.α0^3 := pow_pos (by linarith [hc.1.1.2.1.1]) 3
  have hD : 2 < c.Dmin := hc.2.2.1
  rw [c0,← mul_div_assoc]
  apply (div_lt_iff₀ (by nlinarith [sq_nonneg (c.Dmin-2)] : 0 < 16*c.Dmin^2)).2
  have hscalar : (2 : ℝ) < 16*c.Dmin^2 := by nlinarith [sq_nonneg (c.Dmin-2)]
  nlinarith [mul_lt_mul_of_pos_left hscalar hα]

theorem assemble_uniform (hscaled : ScaledTheoremStatement) (hcfg : ScaledNonemptyStatement)
    (hdilation : DilationStatement) (c : Choices) (hc : Prepared c) :
    UniformHolds c.sc.α0 (c0 c) (c1 c) := by
  have hwhole := hc
  rcases hc with ⟨hcb,hthermal,hroute⟩
  rcases hcb with ⟨hgb,hD0,hDmin,hK0,hR0,hC,hτ,hpow,hcell,hscales,hlocal⟩
  rcases hgb with ⟨htb,hqM,htail,herr⟩
  rcases htb with ⟨hrb,hsc,hH,hHell,ht,hD0gt,hCt,hqu,hqu1⟩
  have hα0 : 2 ≤ c.sc.α0 := hsc.1
  have hαpos : 0 < c.sc.α0 := by linarith
  have hMpos : (0 : ℝ) < c.M := by
    by_cases hzero : c.M = 0
    · norm_num [hzero] at hqM
    · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
  intro a ρ1 ρ2 ha hρ1 hρ12 hdilute
  have hs1 : 0 < SFLean.Skeleton.srho c.sc.α0 a ρ1 :=
    SFLean.Skeleton.q2a_srho_pos hαpos ha hρ1
  have hK0pos : (0 : ℝ) < c.K0 := by exact_mod_cast (by omega : 0 < c.K0)
  refine ⟨SFLean.Skeleton.srho c.sc.α0 a ρ1*c.K0,mul_pos hs1 hK0pos,?_⟩
  intro L hL0 N hρ T hT hTs
  have hL : 0 < L := (mul_pos hs1 hK0pos).trans_le hL0
  let ρ : ℝ := N/L^3
  have hρpos : 0 < ρ := hρ1.trans_le hρ.1
  have hNr : (0 : ℝ) < N := (div_pos_iff_of_pos_right (pow_pos hL 3)).mp hρpos
  have hN : 0 < N := Nat.cast_pos.mp hNr
  let K : ℕ := ⌈L/SFLean.Skeleton.srho c.sc.α0 a ρ⌉₊
  have hsρ : 0 < SFLean.Skeleton.srho c.sc.α0 a ρ :=
    SFLean.Skeleton.q2a_srho_pos hαpos ha hρpos
  have hsmono : SFLean.Skeleton.srho c.sc.α0 a ρ ≤ SFLean.Skeleton.srho c.sc.α0 a ρ1 :=
    SFLean.Skeleton.q2a_srho_antitone hαpos ha hρ1 hρ.1
  have hK0' : c.K0 ≤ K := by
    have hratio : (c.K0 : ℝ) ≤ L/SFLean.Skeleton.srho c.sc.α0 a ρ := by
      apply (le_div_iff₀ hsρ).2
      calc
        (c.K0 : ℝ)*SFLean.Skeleton.srho c.sc.α0 a ρ ≤
            SFLean.Skeleton.srho c.sc.α0 a ρ1*c.K0 := by
          nlinarith [mul_le_mul_of_nonneg_left hsmono (Nat.cast_nonneg c.K0 : (0 : ℝ) ≤ c.K0)]
        _ ≤ L := hL0
    exact_mod_cast hratio.trans (Nat.le_ceil (L/SFLean.Skeleton.srho c.sc.α0 a ρ))
  have hK8 : 8 ≤ K := by omega
  have hK100 : 100 ≤ K := by omega
  have hK2000 : 2000 ≤ K := by omega
  have hKn : 0 < K := by omega
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr hKn
  let σ : ℝ := L/K
  let d : ℝ := N/(K : ℝ)^3
  let α : ℝ := ρ*a*σ^2
  let TK : ℝ := σ^2*T
  have hσ : 0 < σ := div_pos hL hK
  have hd : 0 < d := div_pos hNr (pow_pos hK 3)
  have hTK : 0 < TK := mul_pos (pow_pos hσ 2) hT
  have hδ : 0 < 2*c.t.val := mul_pos (by norm_num) c.t.property
  have hδle : 2*c.t.val ≤ 2 := by linarith
  have hdilute' : ρ*a^3 ≤ 2*(c.sc.α0^3/(16*c.Dmin^2)) :=
    (mul_le_mul_of_nonneg_right hρ.2 (pow_pos ha 3).le).trans hdilute
  have htemp : SFLean.Skeleton.kappaT*c.sc.α0/Real.log c.Dmin ≤ 1/4 := by
    convert hτ using 1 <;> unfold SFLean.Skeleton.kappaT <;> ring
  obtain ⟨hDmin',hDrho,hαlo,hαhi,hthermal',hβ⟩ :=
    SFLean.Skeleton.return_to_units hα0 (by norm_num [SFLean.Skeleton.kappaT])
      (by linarith : 1 < c.Dmin) htemp hδle ha hL hN hdilute' hT hTs hK8
  let p : SlabParams :=
    { N := N
      K := ⟨K,hKn⟩
      α := α
      β := ⟨1/TK,one_div_pos.mpr hTK⟩
      t := c.t
      sc := c.sc
      m := groups c.toGroupChoice d
      M := c.M }
  have hpD : D p = d := rfl
  have hmatch : choiceMatches c.toGroupChoice p := by
    exact ⟨rfl,rfl,rfl,congrArg (groups c.toGroupChoice) hpD.symm⟩
  have hαwin : p.α ∈ Icc (c.sc.α0/2) (2*c.sc.α0) := by
    exact ⟨hαlo,hαhi.trans (by linarith)⟩
  have hDpow : 1/(c.sc.ℓ*(247^3 : ℝ)*c.Ct) ≤ d^(3/4 : ℝ) :=
    hcell.trans (Real.rpow_le_rpow (by linarith) hDmin' (by norm_num))
  have hgroups := SFLean.Skeleton.step7_groups (by norm_num : (0 : ℝ) < 247^3)
    hMpos hCt hsc.2.1 (hpow.trans hDmin') hDpow
  have hm1 : 1 ≤ p.m := by
    have hh : (1 : ℝ) ≤ p.m := by simpa [p,groups] using hgroups.2.2.1
    exact_mod_cast hh
  have hM1 : 1 ≤ p.M := by exact_mod_cast hMpos
  have hstand : standing p :=
    ⟨hsc,hN,hK2000,by change 2 < d; linarith,hαwin,ht,hβ,
      hscales p hmatch hN hDmin' hαwin,hm1,hM1⟩
  have hD0' : c.D0 ≤ D p := hD0.trans hDmin'
  have hthermalwin : p.β.val⁻¹ ≤ c.sc.α0/(16*Real.log (D p)) := by
    change (1/TK)⁻¹ ≤ c.sc.α0/(16*Real.log d)
    rw [one_div,inv_inv]
    have hlog : 0 < Real.log d := Real.log_pos (by linarith)
    have hh : TK ≤ SFLean.Skeleton.kappaT*c.sc.α0/Real.log d :=
      (le_div_iff₀ hlog).2 hthermal'
    convert hh using 1 <;> unfold SFLean.Skeleton.kappaT <;> ring
  have hjoint : jointBound p c.H c.p1 := hthermal.1 p rfl hK100 hN
    (by change 2 < d; linarith) hD0' rfl hαwin hβ hthermalwin
  have hpinput : ScaledInput c p := ⟨hstand,hmatch,hDmin',hK0',hjoint⟩
  have hgas := hcfg p hstand
  have hr : r p = a/σ := by
    dsimp [r,D,p,α,ρ,σ]
    field_simp
    <;> ring
  have hLscale : L/σ = (K : ℝ) := by dsimp [σ]; field_simp
  obtain ⟨hdilate,hfs⟩ := hdilation N L a σ T hN hL ha hσ hT
  have hcfgPhysical : configurationNonempty N L a := by
    apply hdilate.mpr
    rw [hLscale,← hr]
    simpa only [p,PNat.mk_coe] using hgas
  refine ⟨hcfgPhysical,?_⟩
  rw [hfs hcfgPhysical,hLscale,← hr]
  have hbound := hscaled c hwhole p hpinput
  have hlast := SFLean.Skeleton.final_power hαpos ha hρpos hd hDrho hC hδ
  change c1 c*(ρ*a^3)^(3/8 : ℝ) ≤ _
  apply hlast.trans
  have hneg : d^(-(3/4) : ℝ)/(16*Csharp c.toGroupChoice*(2*c.t.val)) =
      1/(16*Csharp c.toGroupChoice*(2*c.t.val)*d^(3/4 : ℝ)) := by
    rw [Real.rpow_neg hd.le]; ring
  rw [hneg]
  simpa [p,D,d,TK,one_div] using hbound.2.2.2.trans hbound.2.2.1

end SFLean.Full.Torus
