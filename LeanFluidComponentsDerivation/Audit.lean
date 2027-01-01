/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

import LeanFluidComponentsDerivation.OccupiedCarrier

#check FluidComponents.fourth_moment_isotropic
#check FluidComponents.third_moment_zero
#check FluidComponents.fourth_moment_diagonal
#check FluidComponents.fourth_moment_mixed
#check FluidComponents.fourth_contraction_isotropic
#check FluidComponents.second_moment_native
#check FluidComponents.native_phase_flux
#check FluidComponents.region_continuity
#check FluidComponents.whole_lattice_charge
#check FluidComponents.onsite_matter_density_deriv
#check FluidComponents.onsite_chi_force_matter_response
#check FluidComponents.onsite_matter_force_chi_response
#check FluidComponents.fixed_chi_local_pressure
#check FluidComponents.fixed_chi_local_pressure_slope
#check FluidComponents.matched_carrier_clock_occupation
#check FluidComponents.matched_carrier_live_and_occupied

#print axioms FluidComponents.fourth_moment_isotropic
#print axioms FluidComponents.region_continuity
#print axioms FluidComponents.fixed_chi_local_pressure
#print axioms FluidComponents.onsite_chi_force_matter_response
#print axioms FluidComponents.matched_carrier_live_and_occupied
