/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.OnsiteResponse
public import C19Core.Extensions.CoarseGraining.OperationalScale

/-!
An exact occupied traveling native phase carrier, reused from C19Core. This
certifies a live Psi--chi background, but its occupation is spatially uniform;
it does not by itself supply a compressible fluid or pressure closure.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining Complex

noncomputable section

#check C19Core.CoarseGraining.periodic_matched_calibration
#check C19Core.CoarseGraining.matched_occupations_pos

/-- The exact phase carrier is occupied but has spatially uniform matter
density. Its traveling phase alone therefore cannot witness a compressible
fluid density mode. -/
theorem calibration_total_matter_density (N : ℕ) [NeZero N]
    (p q s D h : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht₁ : 0 ≤ centeredPhaseRateSq h (clockRate p q s))
    (ht₂ : 0 ≤ centeredPhaseRateSq h (rulerRate p q s D))
    (n : ℕ) (i : PeriodicCubicSite N) :
    density ((calibrationHistory (axisWave N) p q s D h n).psi i) = p + q := by
  simp only [calibrationHistory, stateOfLayer, calibrationLayer]
  simp [density, Fin.sum_univ_three, normSq_mul, axisWave_norm,
    clock_norm _ _ _ _ ht₁, clock_norm _ _ _ _ ht₂,
    normSq_ofReal]
  nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]

/-- The matched occupied native carrier has a positive clock polarization at
every site and layer; its amount is set by the action's exact orbit. -/
theorem matched_carrier_clock_occupation (N : ℕ) [NeZero N] (s slow h : ℝ)
    (hs₁ : s < 19 ^ 2) (hslow : 0 ≤ slow)
    (ht : 0 ≤ centeredPhaseRateSq h
      (clockRate (matchedClockOccupation s slow)
        (matchedRulerOccupation s (axisStencilRate (axisAngle N))) s))
    (n : ℕ) (i : PeriodicCubicSite N) :
    normSq ((calibrationHistory (axisWave N)
      (matchedClockOccupation s slow)
      (matchedRulerOccupation s (axisStencilRate (axisAngle N)))
      s (axisStencilRate (axisAngle N)) h n).psi i 1) =
        matchedClockOccupation s slow := by
  have hD : 0 ≤ axisStencilRate (axisAngle N) := (axisStencilRate_bounds _).1
  have hp := (matched_occupations_pos s (axisStencilRate (axisAngle N)) slow
    hs₁ hD hslow).1
  simp only [calibrationHistory, stateOfLayer, calibrationLayer,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [clock_norm _ _ _ _ ht]
  simpa [normSq_ofReal, pow_two] using Real.sq_sqrt hp.le

/-- One and the same native history has positive occupied matter at all sites
and evolves freely with live chi. The traveling phase is already certified in
C19Core; no density flow or Euler closure is inferred here. -/
theorem matched_carrier_live_and_occupied (N : ℕ) [NeZero N]
    (s slow h : ℝ) (hs : 0 < s) (hs₁ : s < 19 ^ 2)
    (hslow : 0 ≤ slow)
    (ht₁ : 0 ≤ centeredPhaseRateSq h
      (clockRate (matchedClockOccupation s slow)
        (matchedRulerOccupation s (axisStencilRate (axisAngle N))) s))
    (ht₂ : 0 ≤ centeredPhaseRateSq h
      (rulerRate (matchedClockOccupation s slow)
        (matchedRulerOccupation s (axisStencilRate (axisAngle N)))
        s (axisStencilRate (axisAngle N))))
    (ht₃ : 0 ≤ centeredPhaseRateSq h slow) :
    let q := calibrationHistory (axisWave N) (matchedClockOccupation s slow)
      (matchedRulerOccupation s (axisStencilRate (axisAngle N)))
      s (axisStencilRate (axisAngle N)) h
    (∀ n, LeanGauge.advance h (c19Bond (periodicC19Geometry N))
      (q n) (q (n+1)) = q (n+2)) ∧
    (∀ n i, 0 < normSq ((q n).psi i 1)) := by
  dsimp only
  constructor
  · exact periodic_matched_calibration N s slow h hs hs₁ hslow ht₁ ht₂ ht₃
  · intro n i
    rw [matched_carrier_clock_occupation N s slow h hs₁ hslow ht₁ n i]
    exact (matched_occupations_pos s (axisStencilRate (axisAngle N)) slow
      hs₁ (axisStencilRate_bounds _).1 hslow).1

end
end FluidComponents
