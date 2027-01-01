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

**PASS at the exact finite-lattice gate; continuum interpretation open.** Starting from the exact full live centered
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

### Stage 2 proof route and reuse audit (2027-01-01)

The new proof target is a **mechanical** spatial moment built from both native
field velocities and a skew centered spatial difference. First establish the
real two-field pairing directly from C19Core's kinetic metric and prove its
exact centered-step Noether identity: the change of the two-layer momentum is
the native force paired with the spatial difference. The potential variation
must then be expanded into local, exterior-area, and chi-spring terms, with
both bond endpoints. On a finite region, split the result into an antisymmetric
boundary transfer and a named lattice pinning/Umklapp residual. Only after a
long-wave bound may the boundary transfer be called a continuum stress.

Checked local providers and precise scope:

- C19Core `0604380407f4bf6806e378802ae226bcc0826383`:
  `LeanDirac.c3RealPair`, `LeanDirac.kinetic`,
  `LeanGauge.acceleration`, and `LeanGauge.advance` supply the exact native
  pairing and both live forces. Import and compile these in this consumer.
- LeanNoetherDerivation `9e65a09ad93c69622c6a8d0d4e4b70edbe407df1`:
  `canonical_momentum_is_kinetic_directional_derivative` supplies the
  continuous-time kinetic pairing, but its direction is arbitrary and it does
  not choose or conserve a spatial translation generator.
  `translation_flux_is_moment_rate` is an energy-flux moment with an explicit
  position readout, not the missing mechanical momentum. The discrete centered
  identity therefore remains a new implication, not a copy of these theorems.
- LeanMadelungDerivation registered `3449eec58b281509d9b4384b0c2e47199478b1de`
  has `Launch.live_local_momentum_balance` for a polarized scalar product
  field and `MatterJet.continuum_momentum_balance` for a smooth envelope.
  The current local checkout is `3983d0db4b8e389d53458577f6e453e71526ac9e`,
  a different revision; neither theorem can silently be applied to arbitrary
  two-complex-C3 states. A later special-case bridge must pin and compile an
  actual application before claiming reuse.
- LeanStressEnergyDerivation local `41ea17e4f1a4869203bd84ae8ef2165b323d87f8`
  and LeanNoether's `blockEnergy_centered_balance` give the energy row and
  interface power, not a spatial momentum row. Keep that distinction.

The required public source refresh failed because GitHub DNS resolution was
unavailable. This is a discovery coverage gap, not evidence of absence.

### Stage 2 verified result (2027-01-01)

`CenteredMomentum.lean` derives the two-layer full-field kinetic pairing and
its exact one-step force-moment identity from the native centered update.
`C19SpatialMomentum.lean` selects each spatial direction from the C19 weighted
offsets, proves skew symmetry by reversing bonds, and identifies a finite-region
kinematic transfer supported on crossing bonds. `SpatialStress.lean` proves
`c19_region_spatial_balance`: the momentum change is the sum of the action's
potential interface transfer, the kinetic interface transfer, and an explicit
regional potential variation under the C19 directional state. Both Psi and chi
remain live and every force comes from the unchanged C19Core action.

This closes the **exact finite-region balance** alternative in the Stage 2 pass
criterion. The regional potential variation is a lattice pinning/translation
residual; no theorem yet bounds it as lattice spacing tends to zero. The
interface terms provide a three-direction spatial flux precursor, but a
coordinate-face `T_ab` tensor, its continuum limit and physical fluid momentum
identification remain open. Thus Stage 2 is not a Navier–Stokes derivation.

`SpatialConsistency.lean` now proves the normalized C19 directional operator
annihilates constants, returns an affine slope exactly, and has absolute
directional weights summing to one. Consequently its error on a locally
approximately affine scalar field is at most the largest neighbor sampling
error. This is a verified geometric estimate; it does not yet bound the full
nonlinear action residual along a live Ψ–χ history.

The next missing implication is quantitative: rewrite the already proved
`c19TranslationResidual` as neighbor-minus-center work against C19Core's
`siteGradient`, then bound it by a stated per-bond work estimate. This directly
reuses `c19_linked_momentum_action_residual` at owner revision
`b69df9a7863ac81a8d03ec06fa7e804553705f39`, the pinned C19Core
`siteGradient` at `0604380407f4bf6806e378802ae226bcc0826383`, and
`directional_abs_coefficient_sum_one` in this owner. No provider yet establishes
the required smoothness estimate on a live nonlinear history. The theorem must
therefore keep that estimate as an explicit hypothesis and must not present it
as full long-wave convergence. Local proof discovery was rerun for this goal;
public refresh remains blocked by DNS.

`TranslationResidual.lean` now proves that centered rewrite, an exact
per-site bound with no C19 weight amplification, and a full-lattice bound
proportional to the number of sites. It applies the bound to the actual
synchronous two-field update and proves a finite-time drift estimate for an
arbitrary freely evolving history when the same native per-bond force-work
bound holds at every layer. A normalized theorem divides by site count and
keeps the drift estimate independent of lattice size. This is a conditional
analytic estimate, not a
simulation or a proof that initial smoothness persists. The next obligation
is to derive the uniform per-bond estimate from an admissible occupied
initial-data class and native energy/control inequalities. A coordinate-face
stress tensor and its continuum identification also remain open.

The next proof target is the *propagation* of neighbor differences, rather
than assuming a separate bound at every layer. Reuse the compiled
`advance_atSite` and `acceleration_eq_neg_gradient` applications from
`CenteredMomentum.lean` and C19Core pin
`0604380407f4bf6806e378802ae226bcc0826383`. The missing implication is
an exact edge-difference recurrence plus an action-force spatial Lipschitz
estimate. A generic recurrence alone will not prove that the initial field
class stays smooth; the force-difference estimate must retain both Ψ and χ.

`NeighborDynamics.lean` now closes those two immediate implications for the
full action: it proves the exact recurrence, obtains the spatial Lipschitz
constant from C19Core's smooth 19-site force patch, verifies neighbor
commutation for the actual periodic cube, and combines these into a one-step
bound. The bound explicitly requires a current-layer amplitude cap and a
current-layer bond-difference cap. The next unsolved implication is a
long-time bootstrap deriving those caps from two initial layers and native
energy or dispersive control. The direct triangle estimate is insufficient
for a slow-time fluid limit because it permits rapid growth.

The next proof uses C19Core pin
`0604380407f4bf6806e378802ae226bcc0826383`, specifically
`vectorForce_lipschitz`, `native_vector_step`, and
`normed_centered_stability`. On periodic geometry, prove that a one-bond
translation of a freely evolving two-field history is another exact history.
Compare the two histories to propagate an initial two-layer spatial
difference. Retain an explicit amplitude bound over the interval; deriving
it from initial data requires a separate occupied-reference bootstrap.

`SpatialFluxTensor.lean` closes the exact link-flux obligation. Its link
tensor has a momentum index and coordinate-transport index; contraction with
the C19 bond direction reproduces the complete regional boundary transfer.
The same theorem retains the action variation as a lattice pinning residual.
The boundary term changes sign for complementary regions. The tensor is a
derived discrete link readout, not a unique physical fluid stress.
`ShiftStability.lean` additionally propagates initial two-layer field
differences over finite physical time relative to an exact reference under
explicit amplitude and smallness conditions. This does not establish a
useful slow-time hydrodynamic limit. Long-time smoothness, pressure and
constitutive identification belong to Stage 3 and Stage 4.

## Stage 3 — Inviscid continuum closure and pressure

**Required.** Derive a controlled long-wave density/current and stress limit
from the same native equations, using a declared smooth class of exact
solutions or a rigorously bounded asymptotic family. No particle trajectory,
particular moving Choquard profile, or simulation is required for this
mathematical component theorem. Separate convective stress, χ force,
quantum/dispersive stress, and isotropic pressure. Use the occupied acoustic
branches to test, rather than presume, a one-component equation of state.
If two slow branches remain, the appropriate target may be a two-fluid or
multi-component balance, not ordinary single-fluid Euler.

**Pass:** a nonvacuous class of native states and hypotheses, a theorem
deriving the weak or strong inviscid balance from the exact C19 update with
explicit lattice/time remainders, and an action-derived pressure response
that accounts for both occupied acoustic branches. Merely assuming the
continuum balance or convergence of the full stress is not a pass. A
particular moving packet is an optional later application, not the gate.

### Stage 3 first proof target and reuse boundary (2027-01-01)

C19Core pin `0604380407f4bf6806e378802ae226bcc0826383` already proves
`LeanDirac.canonicalUniformSitePotential_deriv`: the exact χ-amplitude
derivative of the occupied onsite V40.5 energy. Reuse that declaration by
compiled `#check` and application; prove only the missing matter-density
response and cross susceptibility of the same energy. Compare the result
with the two live density-visible branches in LeanBogoliubovDerivation.
The local Madelung checkout uses the same C19Core action pin and contains
`MatterJet.stress_madelung` and `live_tracks_moving_choquard`, but its local
commit differs from the registered provider revision; do not silently
import it until exact dependency and theorem compatibility are reviewed.
An onsite susceptibility is a necessary pressure diagnostic, not yet a
macroscopic pressure law or a Stage 3 pass.

### Stage 3 verified partial results (2027-01-01)

`OnsiteResponse.lean` applies the Core occupied local potential and proves
its exact matter-density derivative, both orders of the reciprocal mixed
Psi-chi derivative, and the fixed-chi local Legendre pressure `rho^2/4` with
slope `rho/2`. Neither the chi stress nor the exterior-area/spring
contribution is absorbed into this scalar.

`OccupiedCarrier.lean` reuses Core's exact live matched Psi-chi traveling
wave and proves that the same native history remains occupied at every site
and layer. It also proves the carrier's total matter density is spatially
uniform `p+q`. This is an exact nonvacuum moving-phase control, not a
compressible fluid witness. Its pressure diagnostic cannot be plugged into
the Stage 2 link tensor as a constitutive law without a moving-density family.

`LocalWindowTransfer.lean` proves that the complete reciprocal Psi-chi force
and centered update agree wherever both current neighbor shells and the two
previous center layers agree. It then proves by induction that agreement of
two freely evolving live histories propagates through a shrinking C19 window.
`PeriodicWindow.lean` applies this to the exact integer-to-periodic cubic
projection. `LocalStressTransfer.lean` proves that the full Stage 2 link
tensor, including kinetic, area, and chi-spring terms, agrees on an interior
link when the local fields agree. `BoxWindow.lean` gives an explicit cube:
initial agreement through radius K implies identical origin-link stress at
tick n whenever n+2 <= K. For 2K < L it additionally proves that the periodic
projection is injective on the box, constructs finite initial fields matching
any two infinite initial layers there, evolves those finite fields freely,
and obtains the stress equality without assuming a finite history in advance.
These are exact finite-speed and readout transfer theorems, not simulated
trajectories or an assumed continuum law.

The construction closes the finite preparation condition for any infinite
native history. The registered Madelung provider remains at a different
revision and legacy module boundary. Thus this result does not import its
moving Choquard theorem, prove a moving-density stress limit, or determine
pressure from the two density branches.

`PolarizedHistoryBridge.lean` applies C19Core's exact invariant-polarization
force theorem to prove that three scalar centered recurrences, and its
two-scalar restriction, imply the complete live vector history recurrence.
The unused third chi component vanishes by the native force. The legacy
Madelung source embeds Psi and chi in opposite internal components from this
C19Core representative. `InternalBasisSymmetry.lean` now proves an exact
internal swap of the full force and live history, plus invariance of the
spatial stress and an exact finite-window stress theorem for any history
satisfying the two scalar recurrences. This closes the basis/readout
equivalence without changing the action. The registered moving Choquard proof
still requires a compiled application to this interface.

`AreaErrorTransfer.lean` bounds the live-versus-reference exterior-area bond
and its squared energy, plus the direct chi-spring bond and its squared energy,
from explicit errors in both native scalar fields. It also expands the full
kinematic edge-stress error, exposing temporal increment errors divided by
the timestep. `TemporalErrorTransfer.lean` proves a telescoping bound from
the exact centered force difference and reference defect to that temporal
increment, starting from matched initial layers. These are quantitative
transfer lemmas, not yet a moving-profile application or continuum limit.
`StressPairBound.lean` now bounds all four native kinematic-edge pairings and
their componentwise size. This makes the temporal-increment and position
budgets needed for each edge explicit. It also bounds both endpoint-gradient
errors of a potential link and transfers the potential and kinematic budgets
to each component of the exact C19 spatial flux tensor, retaining the `h`
and `1/h` factors. These are conditional link estimates; no uniform
moving-profile hypotheses have yet been discharged. The Madelung provider's
moving-profile proof now exports its incoming temporal bounds while preserving
the prior public theorem. Its owner PR #6 passed both hosted checks and merged
at `26a3771ab00e1b72f2ac5d0a53d7a215b5badd28`. This remains a separate
mathematical application, not a required simulation for Stage 3.

**Still required for Stage 3:** use the exact Stage 2 native balance to
derive a weak inviscid balance for a declared smooth native field class;
prove the C19 spatial Taylor remainders and centered-time remainder from
the stated regularity bounds; identify each term of the full action-derived
stress and the χ force in that balance; and compare both Bogoliubov density
branches before selecting any scalar pressure. The Madelung moving profile
and its newly exported incoming bounds are available for an independent
application, but are no longer prerequisites for this rules-only proof.
Stage 3 remains open.

The registered Bogoliubov source `bee7f5d0f3cae8ac9c81e5d6540b81ededb86b5b`
already proves `two_matter_sound_speeds`: the same occupied preparation has
two density-visible live acoustic branches with distinct limiting speeds.
`fixed_chi_local_pressure_slope` is therefore only an onsite diagnostic;
it cannot be promoted by itself to a unique scalar fluid pressure closure.
The attempted fresh Workspace discovery for this specific comparison was
blocked by unregistered `LeanMadelungStage3Work` and `LeanWeylLawDerivation`
checkouts, so source inspection was used and the discovery coverage gap
remains explicit. An actual consumer import/application is still required.

### Active Stage 3 execution checkpoint

`WeakMomentumBalance.lean` now proves the first rules-only bridge. Weighting
the exact Stage 2 singleton balances by any real test function yields the
precise difference of that function across every C19 link. The resulting
weak native momentum theorem retains the full three-by-three action-derived
link tensor and the lattice pinning term. This is a finite-lattice identity,
not yet a continuum equation. The next mathematical implication is an
explicit Taylor/remainder estimate for the tested link difference and the
pinning term on a smooth class of native fields; the stress and pressure
identification follow only after that estimate.

`WeakTestTaylor.lean` proves the first of those estimates. Taylor's theorem
constructs each C19 test-function remainder from a bounded second derivative
along the link. The exact action-derived weak balance then differs from its
first-gradient expression by at most `(M * ε² / 4)` times the sum of native
link magnitudes. No continuum flux, pinning cancellation, or equation of
state is assumed. The remaining analytic gates are a uniform link-magnitude
bound at fixed physical scale, a controlled pinning/Umklapp limit, and the
action-derived stress/pressure identification, including both sound branches.

Do not mark Stage 3 complete at a helper lemma, a provider build, or a
conditional tensor estimate. Resume in this order: (1) state the precise
smooth native solution/asymptotic hypotheses and exhibit a nonempty member;
(2) prove the C19 summation-by-parts and Taylor-remainder bridge from the
exact Stage 2 flux and pinning residual to a weak continuum balance;
(3) derive the continuum stress and χ source term from the declared action,
without inserting an Euler law as a hypothesis; (4) identify the pressure
response while preserving the two occupied acoustic branches. The Madelung
moving-profile theorem can test this general result later. A failed step
must record the specific missing implication or counterexample. Keep the
canonical action fixed and do not report a conditional identity with an
assumed continuum limit as the requested Stage 3 pass.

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
with both Ψ and χ changes and their quadratic cross term. A full-field
finite-region candidate momentum balance is proved in `SpatialStress.lean`,
with kinetic and potential boundary terms and a retained lattice residual.
`SpatialConsistency.lean` proves affine exactness and a local sampling-error
bound. `TranslationResidual.lean` proves conditional one-step and finite-time
momentum drift estimates along full live histories. A native theorem preserving
the necessary neighbor-work bound from initial data, a coordinate-face stress
tensor, and physical fluid-momentum identification remain open. Stages 3–5:
open.
No Navier–Stokes claim.
