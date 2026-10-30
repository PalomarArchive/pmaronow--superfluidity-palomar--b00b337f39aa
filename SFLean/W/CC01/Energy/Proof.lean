module

public import SFLean.W.CC01.Energy.Expansion
public import SFLean.W.CC01.Mult.OrbitalRegularity
public import SFLean.W.NIX038.WeakExistence
public import SFLean.W.NIX042.WeakGradient

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.CC01.Energy
open SFLean.Full.Operators SFLean.Full.Normal

theorem orbital_weak : OrbitalWeakStatement := by
  intro n L a ha he
  obtain ⟨K, hK⟩ := SFLean.Full.W.CC01.Mult.orbital_function_lipschitz n L ha he
  have hreal : LipschitzWith K (fun Z : Configuration (n + 1) L =>
      orbital n L a (tailConfiguration Z) (Z 0)) := by
    apply LipschitzWith.of_dist_le_mul
    intro Z W
    simpa only [orbitalFunction, Complex.isometry_ofReal.dist_eq] using hK.dist_le_mul Z W
  exact ⟨NIX038.real_lipschitz_selected_weakGradient hreal, K, hK⟩

theorem orbital_gradient_real (n : ℕ) (L : Length) {a : ℝ}
    (ha : 0 < a) (he : exclusion n L a < 1) :
    ∀ᵐ Z ∂torusLaw (n + 1) L, ∀ c : Fin 3,
      (orbitalGradient n L a (0, c) Z).im = 0 :=
  (NIX027.orbital_gradient_real_of_nodes orbital_weak
    NIX042.RealWeakGradientStatement_holds n L a ha he).mono fun _ h c => h (0, c)

end SFLean.Full.W.CC01.Energy

namespace SFLean.Full.W.CC01

theorem OrbitalWeakStatement_holds : SFLean.Full.Normal.OrbitalWeakStatement :=
  Energy.orbital_weak

theorem TrialEnergyExpansionStatement_holds :
    SFLean.Full.Normal.TrialEnergyExpansionStatement := by
  intro hspectrum _htrial hnorm hderiv _horbital hprod n hn L a ha he hne k p
  exact Energy.energy_identity_of_real hspectrum hnorm hderiv hprod hn L ha he hne k p
    (Energy.orbital_gradient_real n L ha he)

end SFLean.Full.W.CC01
