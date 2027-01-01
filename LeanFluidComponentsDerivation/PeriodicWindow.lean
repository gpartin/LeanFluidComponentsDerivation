/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.LocalWindowTransfer
public import C19Core.Extensions.Stencil

/-!
Exact C19 neighborhood compatibility between the infinite cubic lattice and
its finite periodic quotient. The quotient is a diagnostic boundary device;
the finite-speed theorem says precisely how far boundary identification can
be from an interior observer before it affects a finite-time readout.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

/- A lattice view of the already defined C19Core infinite neighbor map. -/
def infiniteC19Geometry : C19Lattice InfiniteCubicSite where
  neighbor := infiniteC19Neighbor
  neighbor_reverse i d := by
    funext a
    simp [infiniteC19Neighbor, c19_reverse_coord]

def periodicProjection (L : ℕ)
    (i : InfiniteCubicSite) : PeriodicCubicSite L :=
  fun a => (i a : ZMod L)

theorem periodic_projection_neighbors (L : ℕ)
    (i : InfiniteCubicSite) (d : C19Neighbor) :
    periodicProjection L (infiniteC19Geometry.neighbor i d) =
      (periodicC19Geometry L).neighbor (periodicProjection L i) d := by
  funext a
  simp [periodicProjection, infiniteC19Geometry, infiniteC19Neighbor,
    periodicC19Geometry, periodicC19Neighbor, Int.cast_add]

/-- The complete nonlinear two-field force of a periodic field, viewed on
the infinite cubic cover, agrees pointwise with its finite periodic force. -/
theorem periodic_vector_force_lift (L : ℕ)
    (u : VectorLayer (PeriodicCubicSite L))
    (i : InfiniteCubicSite) :
    vectorForce infiniteC19Geometry
      (u ∘ periodicProjection L) i =
      vectorForce (periodicC19Geometry L) u (periodicProjection L i) := by
  apply vector_force_local_transfer
    infiniteC19Geometry (periodicC19Geometry L)
    (periodicProjection L) (u ∘ periodicProjection L) u i
  · rfl
  · intro d
    simp only [Function.comp_apply, periodic_projection_neighbors]

/-- An exact finite periodic native history lifts to an exact local history
on the infinite cubic cover. This uses the same full Psi--chi force at every
site, so periodic wrapping does not change the local governing law. -/
theorem periodic_native_history_lifts (L : ℕ) [NeZero L]
    (h : ℝ) (q : ℕ → State (PeriodicCubicSite L))
    (hq : ∀ n, LeanGauge.advance h (c19Bond (periodicC19Geometry L))
      (q n) (q (n + 1)) = q (n + 2)) :
    VectorHistoryEvolves infiniteC19Geometry h
      (fun n i => vectorLayer (q n) (periodicProjection L i)) := by
  have he := native_history_vector_evolves (periodicC19Geometry L) h q hq
  intro n i
  have hn := he n (periodicProjection L i)
  change vectorLayer (q (n + 2)) (periodicProjection L i) =
    2 • vectorLayer (q (n + 1)) (periodicProjection L i) -
      vectorLayer (q n) (periodicProjection L i) +
      h ^ 2 • vectorForce infiniteC19Geometry
        ((vectorLayer (q (n + 1))) ∘ periodicProjection L) i
  rw [periodic_vector_force_lift]
  exact hn

/-- A live infinite-volume C19 field and a freely evolving finite periodic
field have exactly the same interior readout for the stated number of ticks
when their initial layers agree on a sufficiently wide window. This is the
precise bridge needed before a finite-volume stress result can be applied to
an infinite moving profile. -/
theorem infinite_to_periodic_finite_window (L : ℕ) [NeZero L]
    (h : ℝ) (u : ℕ → VectorLayer InfiniteCubicSite)
    (q : ℕ → State (PeriodicCubicSite L))
    (R : ℕ → InfiniteCubicSite → Prop)
    (hu : VectorHistoryEvolves infiniteC19Geometry h u)
    (hq : ∀ n, LeanGauge.advance h (c19Bond (periodicC19Geometry L))
      (q n) (q (n + 1)) = q (n + 2))
    (hshrink : ∀ n i, R (n + 1) i → R n i)
    (hneighbors : ∀ n i, R (n + 1) i →
      ∀ d, R n (infiniteC19Geometry.neighbor i d))
    (hinit : ∀ i, R 0 i →
      u 0 i = vectorLayer (q 0) (periodicProjection L i) ∧
      u 1 i = vectorLayer (q 1) (periodicProjection L i)) :
    ∀ n i, R n i →
      u n i = vectorLayer (q n) (periodicProjection L i) ∧
      u (n + 1) i = vectorLayer (q (n + 1)) (periodicProjection L i) := by
  exact vector_history_finite_speed_transfer infiniteC19Geometry
    (periodicC19Geometry L) (periodicProjection L) h u
    (fun n => vectorLayer (q n)) R
    (periodic_projection_neighbors L) hshrink hneighbors hu
    (native_history_vector_evolves (periodicC19Geometry L) h q hq) hinit

end
end FluidComponents
