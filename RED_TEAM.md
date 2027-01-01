# Scope and obstruction audit

## What Stage 1 actually proves

The native C19 face/edge weights have zero weighted third moment and the
isotropic fourth moment `M_abcd = 4(δ_abδ_cd + δ_acδ_bd + δ_adδ_bc)`.
The contracted tensor therefore has trace-plus-symmetric-shear shape on any
*test* gradient. This is an exact property of the action geometry, not a
constitutive stress law. The native full two-field update also satisfies
finite-region signed phase-charge continuity through the imported Core
theorem and a compiled regional application.
Stage 2 now also has an exact finite-region candidate mechanical momentum
balance for both live fields, with potential and kinetic boundary transfer
and a lattice translation residual. This uses the native action and centered
update. The bond phase current remains a separate observable. No theorem
identifies the candidate momentum with a positive fluid mass current or a
Newtonian stress.

## Blocking distinctions

- Signed phase charge is not automatically positive fluid mass density.
- A bond phase current or first moment is not automatically conserved
  mechanical momentum. The cubic lattice has discrete spatial translation.
- The energy row proved by LeanStressEnergy does not supply the spatial
  momentum-flux tensor. The Madelung tensor is proved on a narrower smooth
  polarized envelope and cannot be applied to arbitrary full-vector states.
- C19 fourth-moment isotropy determines a possible *tensor shape*. It does
  not establish a finite positive shear coefficient or a relaxation time.
- Microscopic time reversibility and symplecticity require a controlled
  coarse-graining/statistical limit before macroscopic viscosity can be
  inferred. No native damping term is allowed.
- The two density-visible acoustic branches on an occupied background are
  a warning against assuming a unique scalar pressure law.
- The fixed-χ local Legendre pressure `rho^2/4` is derived only from the
  onsite matter-density energy. The full native stress includes live χ and
  spatial bond forces. Using that scalar alone as a fluid equation of state
  would discard part of the action.
- The exact occupied traveling carrier has spatially uniform matter density.
  A traveling phase is not evidence for compressible fluid transport; a
  moving-density history with a matched full stress limit is still needed.
- The public discovery refresh failed on DNS in this research session.
  Pinned local sources and an earlier public index were reviewed; current
  public coverage must be refreshed before a new cross-repository import.
- Exact affine consistency and a scalar sampling-error bound control the
  spatial stencil alone. They do not bound the nonlinear Ψ–χ translation
  residual or prove that a live state remains smooth.
- The new finite-time momentum-drift theorem assumes the per-bond live
  force-work estimate at each layer. It does not derive persistence from two
  prepared layers; it therefore cannot establish continuum stress by itself.
- `NeighborDynamics.lean` now proves the exact two-field neighbor recurrence,
  the bounded-patch action-force Lipschitz estimate, cubic neighbor
  commutation, and a one-step spatial bound on the actual periodic geometry.
  The estimate assumes the current-layer amplitude and bond-difference
  budgets. Iterating its triangle-inequality form alone permits growth; it
  does not prove a small long-wave bound over a fluid observation interval.
- The exact Stage 2 link tensor has a bond-parallel decomposition, but its
  continuum physical interpretation is not unique. The regional theorem
  retains lattice potential variation rather than claiming exact continuous
  spatial-translation conservation. Its complement law is a finite-region
  transfer identity, not a viscosity measurement.
- Shifted-history stability gives a finite-time full Ψ–χ neighbor bound from
  two initial layers relative to any independently exact reference. It
  requires an amplitude margin and a small exponential error budget; these
  may be too restrictive on hydrodynamic slow-time intervals. No occupied
  fluid family is certified by that abstract theorem alone.
- The finite-window transfer constructs an exact periodic comparison for any
  two infinite initial layers and preserves the full Ψ–χ stress on protected
  interior links. It assumes the infinite history obeys the same local native
  recurrence; it does not certify that the legacy Madelung moving profile
  satisfies that interface or provide a slow-time continuum error bound.
- The polarized adapter proves that exact two-scalar centered equations imply
  the full native vector recurrence. The new internal-basis theorem proves
  that the legacy Madelung component assignment preserves the full force,
  live history and spatial stress. It does not prove that the registered
  moving Choquard witness satisfies the adapter's hypotheses. That legacy
  source is not importable by this module project at its currently available
  local pin; the accepted revision has now been fetched, but a compiled
  consumer application remains open.
- Quantitative area and chi-spring bond error bounds now compile, as do the
  exact kinematic-stress error split and force-defect-to-velocity estimate.
  The kinematic term divides a temporal increment by the timestep. The
  accepted Madelung proof obtains incoming temporal bounds internally but
  does not export them in its conclusion. Position and bond tracking alone
  cannot certify the complete tensor uniformly under timestep refinement.
  No cross-repository application or continuum stress limit is claimed.

## Next precise proof target

Establish an occupied moving family and an energy or dispersive bootstrap
that keeps the full live field differences small over the fluid observation
interval. Then use the exact Stage 2 link tensor and action-force bound to
derive a coordinate-face continuum stress
component. Then identify which positive material density and velocity, if any,
share that balance on the same freely evolving state. Import the Madelung
polarized theorem only after checking its exact type and compatible pins in
the consumer.
