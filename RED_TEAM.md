# Scope and obstruction audit

## What Stage 1 actually proves

The native C19 face/edge weights have zero weighted third moment and the
isotropic fourth moment `M_abcd = 4(δ_abδ_cd + δ_acδ_bd + δ_adδ_bc)`.
The contracted tensor therefore has trace-plus-symmetric-shear shape on any
*test* gradient. This is an exact property of the action geometry, not a
constitutive stress law. The native full two-field update also satisfies
finite-region signed phase-charge continuity through the imported Core
theorem and a compiled regional application.
Stage 2 currently has an exact full-vector one-step bond-current increment
under the live native update. It has not identified that current's spatial
moment with conserved material momentum or a Newtonian stress.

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
- The public discovery refresh failed on DNS in this research session.
  Pinned local sources and an earlier public index were reviewed; current
  public coverage must be refreshed before a new cross-repository import.

## Next precise proof target

Choose a candidate full-field momentum readout from the action and derive its
exact one-step finite-region change. Keep both Ψ and χ forces and both bond
endpoints. Split the result into interface flux and explicit lattice residual.
If the residual is nonzero, prove its long-wave bound before claiming the
continuum stress law. Import the Madelung polarized theorem only after checking
its exact type and compatible pins in the consumer.
