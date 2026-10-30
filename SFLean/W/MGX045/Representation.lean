module

public import SFLean.Full.Magnetic.FormNodes
public import SFLean.Full.Operators.Foundation
public import SFLean.W.OPW057.Coercive
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.MGX045

open SFLean.Full.Magnetic
open SFLean.Full.Defs

theorem N14RepresentationStatement_holds :
    SFLean.Full.Magnetic.N14RepresentationStatement := by
  intro hgraph hint hsesqui hcoerc p hp f
  obtain ⟨⟨Q, hQ⟩, _hinj⟩ := hgraph p hp
  have hmem (u : Q) : (u : Jet p) ∈ formDomain p := by
    rw [← hQ]
    exact u.property
  have hclosed : IsClosed (Q : Set (Jet p)) := by
    rw [hQ]
    exact isClosed_closure
  have : CompleteSpace Q := hclosed.completeSpace_coe
  let J : Q →L[ℂ] Hilbert p :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Defs.Paths.Direction p.N) => Hilbert p)
      none).comp Q.subtypeL
  have hJ (u : Q) : J u = Operators.scalar (u : Jet p) := rfl
  obtain ⟨hherm, hlin⟩ := hsesqui hint p hp
  obtain ⟨C, _hC, hlo, hup⟩ := hcoerc hint p hp
  let a : Q → Q → ℂ := fun v u => shiftedPair p v u
  have haherm (v u : Q) : a v u = star (a u v) :=
    hherm u (hmem u) v (hmem v)
  have haadd (v u w : Q) : a v (u + w) = a v u + a v w := by
    simpa [a] using hlin v (hmem v) u (hmem u) w (hmem w) 1 1
  have hasmul (c : ℂ) (v u : Q) : a v (c • u) = c * a v u := by
    simpa [a] using hlin v (hmem v) u (hmem u) u (hmem u) c 0
  let B : Q →L⋆[ℂ] Q →L[ℂ] ℂ :=
    OPW057.boundedHermitianForm a haherm haadd hasmul C
      (fun v u => hup v (hmem v) u (hmem u))
  have hB (v u : Q) : B v u = shiftedPair p v u := rfl
  have hcoer (u : Q) : (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ (B u u).re := by
    have hn := Operators.jetNorm (H := Hilbert p) (ι := Defs.Paths.Direction p.N)
      (u : Jet p)
    have hl := hlo u (hmem u)
    rw [hB]
    change (1 / 2 : ℝ) * ‖(u : Jet p)‖ ^ 2 ≤ _
    nlinarith [sq_nonneg ‖Operators.scalar (u : Jet p)‖]
  obtain ⟨S, hS, _hSnorm⟩ := OPW057.coerciveForm_inverse B (1 / 2) (by norm_num)
    (fun v u => haherm v u) hcoer
  let u : Q := S (J.adjoint f)
  have hsol (v : Q) : shiftedPair p v u = inner ℂ (J v) f := by
    have he := hS (J.adjoint f) v
    rw [hB, ContinuousLinearMap.adjoint_inner_right] at he
    exact he
  refine ⟨(u : Jet p), ⟨hmem u, ?_⟩, ?_⟩
  · intro v hv
    exact hsol ⟨v, by rw [← hQ] at hv; exact hv⟩
  · intro w hw
    let wQ : Q := ⟨w, by change w ∈ (Q : Set (Jet p)); rw [hQ]; exact hw.1⟩
    have he (v : Q) : B v wQ = B v u := by
      rw [hB, hB, hw.2 v (hmem v), hsol, hJ]
    have hz : B (wQ - u) (wQ - u) = 0 := by
      rw [map_sub, he, sub_self]
    have hn : ‖wQ - u‖ = 0 := by
      have hc := hcoer (wQ - u)
      change (1 / 2 : ℝ) * ‖wQ - u‖ ^ 2 ≤ (B (wQ - u) (wQ - u)).re at hc
      rw [hz] at hc
      have hnn := norm_nonneg (wQ - u)
      norm_num only [Complex.zero_re] at hc
      nlinarith
    have hu : wQ = u := sub_eq_zero.mp (norm_eq_zero.mp hn)
    exact congrArg (fun v : Q => (v : Jet p)) hu

end SFLean.Full.W.MGX045
