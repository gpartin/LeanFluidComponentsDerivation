# Fluid components from the C19 action

This project develops reusable fluid balances from the unchanged canonical
V40.5 two-field C19 action. It is a component library for a **later**
Navier–Stokes derivation, not a Navier–Stokes proof. Both complex three-component
fields remain native and live. A continuum fluid density, velocity, pressure,
stress, or viscosity is a derived readout, not an extra lattice register.

The first verified components are the exact weighted C19 third/fourth moments,
their isotropic contraction on a test gradient, and full-field regional
phase-charge transport from the native centered step. These give the geometric
form a later shear response would need. They do **not** give a shear viscosity
coefficient or a physical fluid mass density.
`MomentumFlux.lean` also proves the exact first live-step change of every
full-vector exterior-area bond current. Its area increment contains the Ψ
change, χ change and their quadratic cross term. A site-local directional
phase-current moment then inherits the exact bondwise force-driven change.
This is a current readout, distinct from the candidate mechanical momentum.

Stage 2 now proves an exact finite-region spatial momentum balance for both
native fields. The C19 bond geometry supplies a skew directional difference;
the centered action update yields its momentum change. The balance separates
kinetic and potential interface transfers from an explicit lattice translation
residual. It does not yet prove that the residual vanishes in a continuum
limit or that the interface transfers equal a fluid stress tensor.
The C19 spatial readout also recovers local affine slopes exactly and has a
verified maximum-error bound for approximately affine scalar samples.
The full action momentum residual is now expressed entirely through
neighbor-minus-center Ψ–χ differences. Lean bounds one native step and any
finite run under an explicit uniform per-bond force-work condition, including
a bound per site independent of lattice size; proving
that condition from initial data remains open.
The latest `NeighborDynamics.lean` proof supplies the exact full-field
neighbor recurrence and a local action-force Lipschitz estimate on periodic
C19 geometry. It closes the one-step spatial estimate under explicit live
amplitude and neighbor-difference bounds. The later translation-comparison
proof propagates finite-time neighbor differences from initial layers
relative to an exact reference under explicit amplitude and smallness
conditions.

Stage 2's exact finite-lattice gate now passes: the full Ψ–χ regional
mechanical momentum law has a bond-resolved three-by-three flux readout,
complementary-region antisymmetry, and an exposed lattice potential-variation
residual. A continuum stress, pressure, viscosity and Navier–Stokes equation
remain open.

Stage 3 has three partial results. The occupied local action fixes a
fixed-χ matter pressure candidate `rho^2/4`, its slope `rho/2`, and reciprocal
Ψ–χ cross responses. A separate exact live occupied traveling carrier exists,
but Lean proves its matter density is uniform across the lattice. Neither
result connects the full link tensor to a moving-density Euler balance. The
third result proves exact finite-speed transfer of both live fields and the
full link stress between an infinite C19 history and a freely evolved finite
periodic history. Any two infinite initial layers can be copied to a wide
finite box, giving equal interior stress for a specified finite time. This
removes a finite-boundary preparation obstacle, but the moving Madelung
history and controlled continuum stress limit have not been connected. A
checked adapter shows how the C19Core two-scalar polarized recurrences imply
the full live vector recurrence. `InternalBasisSymmetry.lean` proves that the
legacy Madelung component assignment preserves the complete native force,
live history and spatial stress, then supplies an exact finite-window stress
theorem for any history satisfying those two scalar recurrences. Applying the
registered moving Choquard theorem and proving its continuum stress limit
remain open.
Quantitative transfer lemmas now bound live area and chi-spring bond errors
and derive the temporal-increment estimate needed for kinematic stress.
The moving-profile theorem's internal incoming-energy bounds still need a
compiled connection to the complete native tensor.
Stage 3 remains open.

See [STAGES.md](STAGES.md) for the proof order, reuse map, acceptance
conditions, and open gates. [RED_TEAM.md](RED_TEAM.md) records the current
scientific and formal scope. Existing Madelung, Noether, stress-energy,
Schrödinger–Poisson, Ehrenfest, Bogoliubov, and Liouville results are reviewed
there. No derived viscosity or general fluid closure is claimed yet.

`python3 verify.py` runs the complete owner build and named-theorem axiom
audit in an independently provisioned environment. Local work must instead
enter through the registered C19Workspace Lean 4.37.0 preflight and then run
this verifier with its validated `--lake` and `--packages` arguments.

[Support independent mathematical research](https://emergentphysicslab.com/sponsor)
