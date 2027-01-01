# Fluid component derivation plan

## Finish line and claim boundary

Build the laws needed to *test* a later Navier–Stokes limit from the unchanged
V40.5 C19Core action: conserved density, momentum transport, a full spatial
stress, pressure/constitutive response, and an independently derived viscosity.
No stage may introduce a damping term, fluid velocity register, equation of
state, collision operator, or numerical coefficient into the native update.
The eventual macroscopic equations must be tied to one freely evolving native
history or a controlled statistical family of such histories. A theorem on a
prepared continuum profile is not by itself a theorem on arbitrary native runs.

The proposed final downstream target is a *scoped* compressible balance
`∂t ρ + div(ρu) = 0` and
`∂t(ρu) + div(ρu⊗u + pI + Q − Σvisc) = fχ`, with explicit errors and units.
Incompressibility is a further scaling result, not an initial assumption.
Here `Q` denotes a separately identified quantum/dispersive stress. Its
presence alone does not prove `Σvisc`.

## Discovery and exact reuse boundary

The local Workspace discovery was run before this plan. Closest providers:

- C19Core `LeanDirac.c19_second_moment_isotropic` and
  `LeanDirac.directedActionFlux_eq_inner`, owner checkout
  `0604380407f4bf6806e378802ae226bcc0826383`: native geometry and phase
  flux. The consumer must pin this exact action revision.
- LeanMadelungDerivation `3449eec58b281509d9b4384b0c2e47199478b1de`:
  `Launch.live_local_momentum_balance`, `MatterJet.continuum_momentum_balance`,
  `MatterJet.stress_madelung`, and one moving Choquard convergence theorem.
  Its polarized density/current and profile hypotheses are narrower than
  generic full-vector or many-mode fluid flow. Import only after a compiled
  type/application check against its exact manifest pins.
- LeanNoetherDerivation `9e65a09ad93c69622c6a8d0d4e4b70edbe407df1`:
  finite phase-charge and regional flux balances. Its spatial translation
  readout is an interface, not a general physical momentum theorem.
- LeanStressEnergyDerivation: regional energy row and interface power, not
  the spatial momentum-flux tensor needed here. Check its current public pin
  before any import.
- LeanSchrodingerPoissonDerivation
  `d42cf5db2f4e28dad276ec8cc4f998eda64cebc3`: a live weak-field limit
  and nonzero standing Choquard witness; not an occupied thermal fluid.
- LeanEhrenfestDerivation `2eb46302bfcd9a310312a8da2253eae2bb25d1e1`:
  free packet bond momentum and center motion, not viscous closure.
- LeanBogoliubovDerivation: two density-visible acoustic branches on one
  occupied reference. A unique scalar pressure law cannot be assumed from
  these branches. Check its public pin and hypotheses before import.
- LeanLiouvilleDerivation: finite-step volume and symplectic preservation.
  A viscous *coarse-grained* law is possible only after information is
  transferred into unresolved modes; microscopic damping is not licensed.

The public discovery search also found newer LeanMadelung source at
`85f10163164e11acf61defadbe14c3ff179ce76a`. Registry and public snapshots
differ, so any import requires exact pin and compiled compatibility review.

## Stage 1 — Native geometry and conservation adapters

**Required.** Reuse the action-derived phase flux and finite-region charge
balance rather than copying their proofs. Prove the C19 fourth-order directional
moment: diagonal `Maaaa = 12`, mixed `Maabb = 4` for `a ≠ b`, odd moments zero.
This is the cubic isotropy test needed for a Newtonian shear tensor at leading
long wavelength; it does not establish viscosity. A consumer import and
compiled application must verify each reused declaration.

**Pass:** exact C19 sums and explicit action/charge adapters compile; no
prepared fluid equation is placed into the native force.

## Stage 2 — Local momentum-flux tensor

**Required and currently open.** Starting from the exact full live centered
update, prove a finite-region balance for *both* Ψ and χ momentum readouts.
Derive all bond-endpoint and onsite contributions. Identify the spatial
three-by-three flux `T_ab` and its antisymmetric inter-region transfer. Audit
the lattice's discrete translation symmetry: a first moment of phase charge
or energy is not automatically a conserved physical momentum. Reuse the
Madelung polarized identity as a checked special case.

**Pass:** exact finite-region theorem with boundary flux and explicit centered
work defect, or a precise obstruction showing the proposed momentum readout
cannot satisfy it. No claim of continuum fluid dynamics before this gate.
The full finite lattice has only discrete spatial translation symmetry;
therefore an exact continuum momentum Noether law must not be assumed.
The pass theorem may instead retain an exact lattice pinning/Umklapp residual,
then bound that residual in a controlled long-wave limit.

## Stage 3 — Inviscid continuum closure and pressure

**Required.** Derive a controlled long-wave density/current and stress limit
from the *same* live histories. Separate convective stress, χ force,
quantum/dispersive stress, and isotropic pressure. Use the occupied acoustic
branches to test, rather than presume, a one-component equation of state.
If two slow branches remain, the appropriate target may be a two-fluid or
multi-component balance, not ordinary single-fluid Euler.

**Pass:** a nonzero moving native family, explicit error bounds, a pressure
derivative fixed by the action, and an identified Euler-like balance.

## Stage 4 — Viscous response

**Required for any Navier–Stokes claim; currently open.** Define a physical
coarse-graining family of native states with unresolved modes. Derive the
off-diagonal stress response to a slow shear from the native flux, and prove
the transport coefficient exists, is finite and positive in the declared
limit. A Green–Kubo correlation route is one candidate; local equilibrium,
mixing, scale separation and convergence must be proved or stated as open
hypotheses. A reversible single coherent mode only gives dispersive/quantum
stress and cannot be labeled viscous.

**Pass:** a native-history theorem with a derived coefficient and a quantified
Newtonian stress law, or a no-go for the selected state class.

## Stage 5 — Delivery to the later Navier–Stokes repo

**Required once Stages 1–4 pass.** Package exact theorem types, action pins,
readout definitions, scalings and errors. The downstream derivation must close
compressible Navier–Stokes for a stated history class; an incompressible
version additionally needs a low-Mach or equivalent limit, density control,
and a divergence-free velocity theorem. Boundary conditions and physical unit
calibration are separate obligations.

## Red-team gates

1. Do not call Madelung quantum stress viscosity.
2. Do not infer a generic momentum law from one boosted Choquard witness.
3. Do not erase live χ or its reciprocal energy exchange.
4. Do not infer a unique pressure from one sound speed while another native
   density branch exists.
5. Do not infer positive viscosity from symplecticity or energy conservation.
6. Do not equate lattice coordinates/ticks with physical ruler/clock units.
7. Do not combine distinct existential backgrounds as one fluid history.

## Current status

Stage 1: complete at the stated algebraic scope. Native full-field
finite-region phase-charge balance and the exact third/fourth C19 moments,
including the trace-plus-symmetric-shear contraction, compile in
`Geometry.lean` and `Balance.lean`. `Audit.lean` checks provider applications
and kernel axiom reports. The signed charge has not been identified with
nonnegative fluid mass density. Stage 2 has a verified first transport step:
`MomentumFlux.lean` expands the exact live full-vector exterior-area change
and the next-step directed current and site-local directional current moment,
with both Ψ and χ changes and their quadratic cross term. A full mechanical
momentum density, regional spatial stress and long-wave lattice-residual bound
remain open. Stages 3–5: open.
No Navier–Stokes claim.
