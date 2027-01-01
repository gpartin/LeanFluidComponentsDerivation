/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.PolarizedHistoryBridge

/-!
The legacy moving-profile source uses the first chi and second Psi internal
components, whereas C19Core's current polarized representative uses the
second chi and first Psi components. This file checks the internal swap on the
actual native action readouts before those histories can be identified.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

def swapC3 (v : C3) : C3 := ![v 1, v 0, v 2]

def swapArea (v : C3) : C3 := ![-v 0, v 2, v 1]

def swapSiteVector (v : SiteVector) : SiteVector :=
  (swapC3 v.1, swapC3 v.2)

def swapState {S : Type} (q : State S) : State S :=
  ⟨fun i => swapC3 (q.psi i), fun i => swapC3 (q.chi i)⟩

theorem swap_c3_involutive (v : C3) : swapC3 (swapC3 v) = v := by
  funext j
  fin_cases j <;> rfl

theorem swap_density (v : C3) : density (swapC3 v) = density v := by
  simp [density, swapC3, Fin.sum_univ_three]
  ring

theorem swap_wedge (u v : C3) :
    wedge (swapC3 u) (swapC3 v) = swapArea (wedge u v) := by
  funext j
  fin_cases j <;> simp [wedge, swapC3, swapArea]

theorem swap_c3RealPair (u v : C3) :
    c3RealPair (swapC3 u) (swapC3 v) = c3RealPair u v := by
  simp [c3RealPair, swapC3, Fin.sum_univ_three]
  ring

theorem swap_pair (u v : SiteVector) :
    pair (swapSiteVector u) (swapSiteVector v) = pair u v := by
  simp [pair, swapSiteVector, swap_c3RealPair]

theorem swap_area_realPair (u v : C3) :
    c3RealPair (swapArea u) (swapArea v) = c3RealPair u v := by
  simp [c3RealPair, swapArea, Fin.sum_univ_three]
  ring

theorem swap_c3_add (u v : C3) :
    swapC3 (u + v) = swapC3 u + swapC3 v := by
  funext j
  fin_cases j <;> simp [swapC3]

theorem swap_c3_sub (u v : C3) :
    swapC3 (u - v) = swapC3 u - swapC3 v := by
  funext j
  fin_cases j <;> simp [swapC3]

theorem swap_c3_neg (u : C3) : swapC3 (-u) = -swapC3 u := by
  funext j
  fin_cases j <;> simp [swapC3]

theorem swap_c3_real_scale (r : ℝ) (u : C3) :
    swapC3 (c3ScaleReal r u) = c3ScaleReal r (swapC3 u) := by
  funext j
  fin_cases j <;> simp [swapC3, c3ScaleReal]

theorem swap_area_sub (u v : C3) :
    swapArea (u - v) = swapArea u - swapArea v := by
  funext j
  fin_cases j <;> simp [swapArea]
  ring

theorem swap_area_neg (u : C3) : swapArea (-u) = -swapArea u := by
  funext j
  fin_cases j <;> simp [swapArea]

theorem swap_wedge_adjoint (u z : C3) :
    wedgeAdjoint (swapC3 u) (swapArea z) = swapC3 (wedgeAdjoint u z) := by
  funext j
  fin_cases j <;> simp [wedgeAdjoint, swapC3, swapArea]
  ring

theorem atSite_swapState {S : Type} (q : State S) (i : S) :
    atSite (swapState q) i = swapSiteVector (atSite q i) := rfl

theorem directional_state_swap {S : Type} (g : C19Lattice S)
    (axis : Fin 3) (q : State S) :
    c19DirectionalState g axis (swapState q) =
      swapState (c19DirectionalState g axis q) := by
  apply state_ext
  · funext i j
    fin_cases j <;> simp [c19DirectionalState, swapState, swapC3]
  · funext i j
    fin_cases j <;> simp [c19DirectionalState, swapState, swapC3]

theorem area_difference_swap {S : Type} (q : State S) (e : Bond S) :
    bondAreaDifference (swapState q) e =
      swapArea (bondAreaDifference q e) := by
  simp [bondAreaDifference, difference_eq_sub, swapState,
    swap_wedge, swap_area_sub]

theorem chi_difference_swap {S : Type} (q : State S) (e : Bond S) :
    chiBondDifference (swapState q) e =
      swapC3 (chiBondDifference q e) := by
  simp [chiBondDifference, difference_eq_sub, swapState, swap_c3_sub]

theorem area_gradient_swap {S : Type} (q : State S) (e : Bond S) (i : S) :
    areaGradient (swapState q) e i =
      swapSiteVector (areaGradient q e i) := by
  simp only [areaGradient]
  rw [area_difference_swap]
  rw [← swap_area_neg]
  simp [swapState, swapSiteVector, swap_wedge_adjoint,
    swap_c3_real_scale, swap_c3_neg]

theorem spring_gradient_swap {S : Type} (q : State S) (e : Bond S) :
    springGradient (swapState q) e =
      swapSiteVector (springGradient q e) := by
  simp only [springGradient]
  rw [chi_difference_swap]
  apply Prod.ext
  · funext j
    fin_cases j <;> simp [swapSiteVector, swapC3]
  · funext j
    fin_cases j <;> simp [swapSiteVector, swapC3, c3ScaleReal]

theorem swap_site_vector_add (u v : SiteVector) :
    swapSiteVector (u + v) = swapSiteVector u + swapSiteVector v := by
  apply Prod.ext <;> simp [swapSiteVector, swap_c3_add]

theorem endpoint_gradient_swap {S : Type} (q : State S)
    (e : Bond S) (i : S) :
    endpointGradient (swapState q) e i =
      swapSiteVector (endpointGradient q e i) := by
  simp only [endpointGradient, area_gradient_swap, spring_gradient_swap,
    swap_site_vector_add]

theorem potential_link_swap {S : Type} (g : C19Lattice S)
    (axis : Fin 3) (q : State S) (e : C19Edge S) :
    c19PotentialLink g axis (swapState q) e =
      c19PotentialLink g axis q e := by
  simp only [c19PotentialLink, endpoint_gradient_swap,
    directional_state_swap, atSite_swapState, swap_pair]

theorem kinematic_edge_swap {S : Type} (g : C19Lattice S)
    (axis : Fin 3) (old now : State S) (e : C19Edge S) :
    c19KinematicEdge g axis (swapState old) (swapState now) e =
      c19KinematicEdge g axis old now e := by
  simp [c19KinematicEdge, atSite_swapState, swap_pair]

/-- The full kinetic, exterior-area and chi-spring C19 link stress is
unchanged by the common internal basis swap used by the legacy Madelung
embedding. This is an exact native readout symmetry, with chi live. -/
theorem spatial_flux_tensor_swap {S : Type} (g : C19Lattice S)
    (h : ℝ) (old now : State S) (a b : Fin 3) (e : C19Edge S) :
    c19SpatialFluxTensor h g (swapState old) (swapState now) a b e =
      c19SpatialFluxTensor h g old now a b e := by
  simp [c19SpatialFluxTensor, c19MomentumLink, potential_link_swap,
    kinematic_edge_swap]

def legacyPolarizedLayer {S : Type} (p c : S → ℂ) : VectorLayer S :=
  fun i => (![0, p i, 0], ![c i, 0, 0])

theorem swap_polarized_layer {S : Type} (p c : S → ℂ) :
    swapState (stateOfLayer (polarizedLayer p c (fun _ => 0))) =
      stateOfLayer (legacyPolarizedLayer p c) := by
  apply state_ext
  · funext i j
    fin_cases j <;> simp [swapState, stateOfLayer, polarizedLayer,
      legacyPolarizedLayer, swapC3]
  · funext i j
    fin_cases j <;> simp [swapState, stateOfLayer, polarizedLayer,
      legacyPolarizedLayer, swapC3]

theorem legacy_polarized_stress_eq {S : Type} (g : C19Lattice S)
    (h : ℝ) (pOld cOld pNow cNow : S → ℂ)
    (a b : Fin 3) (e : C19Edge S) :
    c19SpatialFluxTensor h g
      (stateOfLayer (legacyPolarizedLayer pOld cOld))
      (stateOfLayer (legacyPolarizedLayer pNow cNow)) a b e =
    c19SpatialFluxTensor h g
      (stateOfLayer (polarizedLayer pOld cOld (fun _ => 0)))
      (stateOfLayer (polarizedLayer pNow cNow (fun _ => 0))) a b e := by
  rw [← swap_polarized_layer pOld cOld,
    ← swap_polarized_layer pNow cNow]
  exact spatial_flux_tensor_swap g h _ _ a b e

def swapChannels (v : SiteVector) : SiteVector :=
  (swapArea v.1, swapC3 v.2)

theorem channels_swap (v : SiteVector) :
    channels (swapSiteVector v) = swapChannels (channels v) := by
  simp [channels, swapSiteVector, swapChannels, swap_wedge]

theorem swap_channels_add (u v : SiteVector) :
    swapChannels (u + v) = swapChannels u + swapChannels v := by
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [swapChannels, swapArea, swapC3]; ring

theorem swap_channels_sub (u v : SiteVector) :
    swapChannels (u - v) = swapChannels u - swapChannels v := by
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [swapChannels, swapArea, swapC3]; ring

theorem swap_channels_smul (r : ℝ) (u : SiteVector) :
    swapChannels (r • u) = r • swapChannels u := by
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [swapChannels, swapArea, swapC3, Complex.real_smul]

theorem swap_channels_sum {α : Type} (s : Finset α)
    (f : α → SiteVector) :
    swapChannels (∑ x ∈ s, f x) = ∑ x ∈ s, swapChannels (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [swapChannels, swapArea, swapC3]
  | @insert x s hx ih => simp [hx, swap_channels_add, ih]

theorem vector_stencil_swap {S : Type} (g : C19Lattice S)
    (u : VectorLayer S) (i : S) :
    vectorStencil g (swapChannels ∘ u) i =
      swapChannels (vectorStencil g u i) := by
  unfold vectorStencil
  rw [swap_channels_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp [Function.comp_apply, swap_channels_sub, swap_channels_smul]

theorem local_force_swap (v : SiteVector) :
    localForce (swapSiteVector v) = swapSiteVector (localForce v) := by
  simp [localForce, onsiteGradient, stateOfLayer, swapSiteVector,
    swap_c3_neg, swap_c3_real_scale, swap_density]

theorem transport_response_swap (v d : SiteVector) :
    transportResponse (swapSiteVector v) (swapChannels d) =
      swapSiteVector (transportResponse v d) := by
  apply Prod.ext
  · simp [transportResponse, swapSiteVector, swapChannels,
      swap_wedge_adjoint, swap_c3_real_scale]
  · simp [transportResponse, swapSiteVector, swapChannels,
      swap_wedge_adjoint, swap_c3_real_scale,
      swap_c3_neg, swap_c3_add]

theorem vector_force_swap {S : Type} (g : C19Lattice S)
    (u : VectorLayer S) (i : S) :
    vectorForce g (swapSiteVector ∘ u) i =
      swapSiteVector (vectorForce g u i) := by
  simp only [vectorForce, Function.comp_apply]
  rw [local_force_swap]
  have hc : (channels ∘ swapSiteVector ∘ u) =
      (swapChannels ∘ channels ∘ u) := by
    funext j
    exact channels_swap (u j)
  rw [hc, vector_stencil_swap, transport_response_swap,
    swap_site_vector_add]

theorem swap_site_vector_sub (u v : SiteVector) :
    swapSiteVector (u - v) = swapSiteVector u - swapSiteVector v := by
  apply Prod.ext <;> simp [swapSiteVector, swap_c3_sub]

theorem swap_site_vector_smul (r : ℝ) (u : SiteVector) :
    swapSiteVector (r • u) = r • swapSiteVector u := by
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [swapSiteVector, swapC3, Complex.real_smul]

theorem swap_site_vector_two_smul (u : SiteVector) :
    swapSiteVector (2 • u) = 2 • swapSiteVector u := by
  simp [two_smul, swap_site_vector_add]

theorem swap_site_vector_two_mul (u : SiteVector) :
    swapSiteVector (2 * u) = 2 * swapSiteVector u := by
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [swapSiteVector, swapC3]

/-- The full nonlinear Psi--chi history remains a freely evolving history
after the common internal basis swap. No fields are projected or held. -/
theorem swapped_vector_history_live {S : Type} (g : C19Lattice S)
    (h : ℝ) (u : ℕ → VectorLayer S)
    (hu : VectorHistoryEvolves g h u) :
    VectorHistoryEvolves g h
      (fun n i => swapSiteVector (u n i)) := by
  intro n i
  change swapSiteVector (u (n + 2) i) =
    2 • swapSiteVector (u (n + 1) i) - swapSiteVector (u n i) +
      h ^ 2 • vectorForce g (swapSiteVector ∘ u (n + 1)) i
  rw [vector_force_swap]
  rw [hu n i]
  simp [swap_site_vector_add, swap_site_vector_sub,
    swap_site_vector_smul, swap_site_vector_two_mul]

/-- The scalar-polarized live recurrence also holds in the internal basis
used by the existing Madelung moving-profile construction. -/
theorem legacy_polarized_history_live (h : ℝ)
    (a b : ℕ → InfiniteCubicSite → ℂ)
    (ha : ∀ n i, a (n + 2) i =
      2 * a (n + 1) i - a n i + (h : ℂ)^2 *
        polarizedPsiForce infiniteC19Geometry
          (a (n + 1)) (b (n + 1)) (fun _ => 0) i)
    (hb : ∀ n i, b (n + 2) i =
      2 * b (n + 1) i - b n i + (h : ℂ)^2 *
        polarizedChiForce infiniteC19Geometry
          (a (n + 1)) (b (n + 1)) (fun _ => 0) i) :
    VectorHistoryEvolves infiniteC19Geometry h
      (fun n => legacyPolarizedLayer (a n) (b n)) := by
  have hcore := polarized_two_field_history_live h a b ha hb
  have hswap := swapped_vector_history_live infiniteC19Geometry h
    (fun n => polarizedLayer (a n) (b n) (fun _ => 0)) hcore
  convert hswap using 1
  funext n i
  simp [legacyPolarizedLayer, polarizedLayer, swapSiteVector, swapC3]

/-- The reversed-basis scalar history has the same exact origin stress as a
freely evolving finite periodic C19 preparation throughout its protected
window. The two scalar recurrences are explicit hypotheses. -/
theorem legacy_polarized_stress_finite_window
    (L K n : ℕ) [NeZero L] (hwidth : 2 * K < L)
    (h : ℝ) (a b : ℕ → InfiniteCubicSite → ℂ)
    (ha : ∀ m i, a (m + 2) i =
      2 * a (m + 1) i - a m i + (h : ℂ)^2 *
        polarizedPsiForce infiniteC19Geometry
          (a (m + 1)) (b (m + 1)) (fun _ => 0) i)
    (hb : ∀ m i, b (m + 2) i =
      2 * b (m + 1) i - b m i + (h : ℂ)^2 *
        polarizedChiForce infiniteC19Geometry
          (a (m + 1)) (b (m + 1)) (fun _ => 0) i)
    (hn : n + 2 ≤ K) (d : C19Neighbor) (axis1 axis2 : Fin 3) :
    ∃ q : ℕ → State (PeriodicCubicSite L),
      (∀ m, LeanGauge.advance h (c19Bond (periodicC19Geometry L))
        (q m) (q (m + 1)) = q (m + 2)) ∧
      c19SpatialFluxTensor h infiniteC19Geometry
        (stateOfLayer (legacyPolarizedLayer (a n) (b n)))
        (stateOfLayer (legacyPolarizedLayer (a (n + 1)) (b (n + 1))))
        axis1 axis2 ((fun _ => 0), d) =
      c19SpatialFluxTensor h (periodicC19Geometry L)
        (q n) (q (n + 1)) axis1 axis2
        (periodicProjection L (fun _ => 0), d) := by
  exact box_stress_origin_from_prepared L K n hwidth h
    (fun m => legacyPolarizedLayer (a m) (b m))
    (legacy_polarized_history_live h a b ha hb) hn d axis1 axis2

end
end FluidComponents
