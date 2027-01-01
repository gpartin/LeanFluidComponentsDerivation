/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.SpatialFluxTensor
public import C19Core.Background

/-!
The occupied local V40.5 action fixes two coupled density responses. These
onsite derivatives are an input to pressure analysis, not a constitutive
fluid pressure or a Navier--Stokes closure.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac

noncomputable section

#check LeanDirac.canonicalUniformSitePotential
#check LeanDirac.canonicalUniformSitePotential_deriv

/-- Matter-density derivative of the same occupied local action whose
chi-amplitude derivative is already proved in C19Core. -/
theorem onsite_matter_density_deriv (rho r : ℝ) :
    deriv (fun x => canonicalUniformSitePotential x r) rho =
      r ^ 2 / 2 + rho / 2 := by
  have hlin := (hasDerivAt_id' rho).const_mul (r ^ 2 / 2)
  have hquad := ((hasDerivAt_id' rho).pow 2).div_const 4
  unfold canonicalUniformSitePotential
  apply HasDerivAt.deriv
  convert (hlin.add hquad).const_add (substrateRadialWell chi0 (r ^ 2)) using 1
  · funext x
    simp only [Pi.add_apply, Pi.pow_apply]
    ring
  · simp
    ring

/-- The reciprocal mixed derivative: changing matter population shifts the
chi-amplitude force by exactly the local chi amplitude. -/
theorem onsite_chi_force_matter_response (rho r : ℝ) :
    deriv (fun x => deriv (canonicalUniformSitePotential x) r) rho = r := by
  have he (x : ℝ) := canonicalUniformSitePotential_deriv x r
  simp_rw [he]
  have hf : (fun x : ℝ => 3 * r * (r ^ 2 - 361) ^ 5 / 19 ^ 8 + x * r) =
      (fun x : ℝ => 3 * r * (r ^ 2 - 361) ^ 5 / 19 ^ 8 + r * x) := by
    funext x
    ring
  rw [hf]
  convert (((hasDerivAt_id' rho).const_mul r).const_add
    (3 * r * (r ^ 2 - 361) ^ 5 / 19 ^ 8)).deriv using 1; ring

/-- The opposite mixed derivative agrees: chi-amplitude changes the local
matter-density response by exactly r. This is reciprocal action coupling. -/
theorem onsite_matter_force_chi_response (rho r : ℝ) :
    deriv (fun x => deriv (fun y => canonicalUniformSitePotential y x) rho) r = r := by
  have he (x : ℝ) := onsite_matter_density_deriv rho x
  simp_rw [he]
  have hf : (fun x : ℝ => x ^ 2 / 2 + rho / 2) =
      (fun x : ℝ => rho / 2 + ((fun y : ℝ => y) ^ 2) x / 2) := by
    funext x
    simp [Pi.pow_apply]
    ring
  rw [hf]
  convert ((((hasDerivAt_id' r).pow 2).div_const 2).const_add (rho / 2)).deriv using 1; ring

/-- Legendre pressure of the local matter-density part at fixed chi amplitude.
The chi well is subtracted explicitly, so this does not yet include transport
or a dynamical chi contribution to macroscopic stress. -/
theorem fixed_chi_local_pressure (rho r : ℝ) :
    rho * deriv (fun x => canonicalUniformSitePotential x r) rho -
      canonicalUniformSitePotential rho r + substrateRadialWell chi0 (r ^ 2) =
        rho ^ 2 / 4 := by
  rw [onsite_matter_density_deriv]
  unfold canonicalUniformSitePotential
  ring

/-- The fixed-chi local pressure slope is determined by the action. -/
theorem fixed_chi_local_pressure_slope (rho : ℝ) :
    deriv (fun x : ℝ => x ^ 2 / 4) rho = rho / 2 := by
  convert (((hasDerivAt_id' rho).pow 2).div_const 4).deriv using 1; ring

end
end FluidComponents
