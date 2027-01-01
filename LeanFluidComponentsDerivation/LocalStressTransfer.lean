/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.PeriodicWindow
public import LeanFluidComponentsDerivation.SpatialFluxTensor

/-!
Transport of the exact local stress readout under a C19 lattice map. The
global action balance still requires a finite lattice; these link quantities
are local and can be evaluated on an infinite cubic cover.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

def pullState {S T : Type} (f : S → T) (q : State T) : State S where
  psi i := q.psi (f i)
  chi i := q.chi (f i)

@[simp] theorem atSite_pullState {S T : Type} (f : S → T)
    (q : State T) (i : S) :
    atSite (pullState f q) i = atSite q (f i) := rfl

/-- The derived C19 spatial direction commutes with a neighbor-preserving
map of sites, without assuming either site set is finite. -/
theorem directional_state_pull {S T : Type}
    (g : C19Lattice S) (g' : C19Lattice T) (f : S → T)
    (hmap : ∀ i d, f (g.neighbor i d) = g'.neighbor (f i) d)
    (a : Fin 3) (q : State T) :
    c19DirectionalState g a (pullState f q) =
      pullState f (c19DirectionalState g' a q) := by
  have hψ : (c19DirectionalState g a (pullState f q)).psi =
      (pullState f (c19DirectionalState g' a q)).psi := by
    funext i j
    simp [c19DirectionalState, pullState, hmap]
  have hχ : (c19DirectionalState g a (pullState f q)).chi =
      (pullState f (c19DirectionalState g' a q)).chi := by
    funext i j
    simp [c19DirectionalState, pullState, hmap]
  exact State.mk.injEq .. |>.mpr ⟨hψ, hχ⟩

/-- The complete action bond-endpoint gradient, including both area and chi
spring terms, commutes with the same local map. -/
theorem endpoint_gradient_pull {S T : Type}
    (g : C19Lattice S) (g' : C19Lattice T) (f : S → T)
    (hmap : ∀ i d, f (g.neighbor i d) = g'.neighbor (f i) d)
    (q : State T) (i j : S) (d : C19Neighbor) :
    endpointGradient (pullState f q) (c19Bond g (i, d)) j =
      endpointGradient q (c19Bond g' (f i, d)) (f j) := by
  simp [endpointGradient, areaGradient, springGradient,
    bondAreaDifference, chiBondDifference, pullState, c19Bond, hmap]

/-- Both endpoint contributions to the local potential link are preserved. -/
theorem potential_link_pull {S T : Type}
    (g : C19Lattice S) (g' : C19Lattice T) (f : S → T)
    (hmap : ∀ i d, f (g.neighbor i d) = g'.neighbor (f i) d)
    (a : Fin 3) (q : State T) (i : S) (d : C19Neighbor) :
    c19PotentialLink g a (pullState f q) (i, d) =
      c19PotentialLink g' a q (f i, d) := by
  change pair (endpointGradient (pullState f q) (c19Bond g (i, d)) i)
      (atSite (c19DirectionalState g a (pullState f q)) i) +
      pair (endpointGradient (pullState f q) (c19Bond g (i, d))
        (g.neighbor i d))
        (atSite (c19DirectionalState g a (pullState f q))
          (g.neighbor i d)) =
    pair (endpointGradient q (c19Bond g' (f i, d)) (f i))
      (atSite (c19DirectionalState g' a q) (f i)) +
    pair (endpointGradient q (c19Bond g' (f i, d))
      (g'.neighbor (f i) d))
      (atSite (c19DirectionalState g' a q) (g'.neighbor (f i) d))
  rw [endpoint_gradient_pull g g' f hmap q i i d,
    endpoint_gradient_pull g g' f hmap q i (g.neighbor i d) d,
    directional_state_pull g g' f hmap a q]
  simp only [atSite_pullState, hmap]

theorem kinematic_edge_pull {S T : Type}
    (g : C19Lattice S) (g' : C19Lattice T) (f : S → T)
    (hmap : ∀ i d, f (g.neighbor i d) = g'.neighbor (f i) d)
    (a : Fin 3) (old now : State T) (i : S) (d : C19Neighbor) :
    c19KinematicEdge g a (pullState f old) (pullState f now) (i, d) =
      c19KinematicEdge g' a old now (f i, d) := by
  simp [c19KinematicEdge, atSite_pullState, hmap]

/-- The full action-derived local link momentum survives finite/infinite
pullback, including its kinetic and reciprocal potential parts. -/
theorem momentum_link_pull {S T : Type}
    (g : C19Lattice S) (g' : C19Lattice T) (f : S → T)
    (hmap : ∀ i d, f (g.neighbor i d) = g'.neighbor (f i) d)
    (h : ℝ) (a : Fin 3) (old now : State T) (i : S)
    (d : C19Neighbor) :
    c19MomentumLink h g a (pullState f old) (pullState f now) (i, d) =
      c19MomentumLink h g' a old now (f i, d) := by
  simp only [c19MomentumLink, potential_link_pull g g' f hmap,
    kinematic_edge_pull g g' f hmap]

/-- The three-by-three local link tensor also transfers exactly. -/
theorem spatial_flux_tensor_pull {S T : Type}
    (g : C19Lattice S) (g' : C19Lattice T) (f : S → T)
    (hmap : ∀ i d, f (g.neighbor i d) = g'.neighbor (f i) d)
    (h : ℝ) (a b : Fin 3) (old now : State T) (i : S)
    (d : C19Neighbor) :
    c19SpatialFluxTensor h g (pullState f old) (pullState f now) a b (i, d) =
      c19SpatialFluxTensor h g' old now a b (f i, d) := by
  simp only [c19SpatialFluxTensor, momentum_link_pull g g' f hmap]

/-- A directional stress factor at one site depends only on that site's C19
neighbor layer. -/
theorem directional_state_local_congr {S : Type}
    (g : C19Lattice S) (a : Fin 3) (q r : State S) (i : S)
    (hn : ∀ d, atSite q (g.neighbor i d) =
      atSite r (g.neighbor i d)) :
    atSite (c19DirectionalState g a q) i =
      atSite (c19DirectionalState g a r) i := by
  rw [directional_state_atSite, directional_state_atSite]
  apply Finset.sum_congr rfl
  intro d _
  rw [hn d]

/-- The reciprocal action endpoint force requires only the site and the two
endpoints of its C19 bond. -/
theorem endpoint_gradient_local_congr {S : Type}
    (g : C19Lattice S) (q r : State S)
    (i j : S) (d : C19Neighbor)
    (hs : atSite q i = atSite r i)
    (ht : atSite q (g.neighbor i d) =
      atSite r (g.neighbor i d))
    (hj : atSite q j = atSite r j) :
    endpointGradient q (c19Bond g (i, d)) j =
      endpointGradient r (c19Bond g (i, d)) j := by
  have hψs := congrArg Prod.fst hs
  have hχs := congrArg Prod.snd hs
  have hψt := congrArg Prod.fst ht
  have hχt := congrArg Prod.snd ht
  have hψj := congrArg Prod.fst hj
  have hχj := congrArg Prod.snd hj
  simp [endpointGradient, areaGradient, springGradient,
    bondAreaDifference, chiBondDifference, c19Bond,
    atSite] at hψs hχs hψt hχt hψj hχj ⊢
  simp [hψs, hχs, hψt, hχt, hψj, hχj]

/-- The complete link stress has a two-endpoint, one-neighbor-shell
dependence. This is the local condition needed to apply the finite-speed
window theorem to a stress readout. -/
theorem spatial_flux_tensor_local_congr {S : Type}
    (g : C19Lattice S) (h : ℝ) (a b : Fin 3)
    (old now old' now' : State S) (i : S) (d : C19Neighbor)
    (hoS : atSite old i = atSite old' i)
    (hoT : atSite old (g.neighbor i d) =
      atSite old' (g.neighbor i d))
    (hnS : atSite now i = atSite now' i)
    (hnT : atSite now (g.neighbor i d) =
      atSite now' (g.neighbor i d))
    (hns : ∀ e, atSite now (g.neighbor i e) =
      atSite now' (g.neighbor i e))
    (hnt : ∀ e, atSite now (g.neighbor (g.neighbor i d) e) =
      atSite now' (g.neighbor (g.neighbor i d) e)) :
    c19SpatialFluxTensor h g old now a b (i, d) =
      c19SpatialFluxTensor h g old' now' a b (i, d) := by
  have hdS := directional_state_local_congr g a now now' i hns
  have hdT := directional_state_local_congr g a now now'
    (g.neighbor i d) hnt
  have heS := endpoint_gradient_local_congr g now now' i i d hnS hnT hnS
  have heT := endpoint_gradient_local_congr g now now' i
    (g.neighbor i d) d hnS hnT hnT
  have hp : c19PotentialLink g a now (i, d) =
      c19PotentialLink g a now' (i, d) := by
    change pair (endpointGradient now (c19Bond g (i, d)) i)
        (atSite (c19DirectionalState g a now) i) +
        pair (endpointGradient now (c19Bond g (i, d))
          (g.neighbor i d))
          (atSite (c19DirectionalState g a now) (g.neighbor i d)) =
      pair (endpointGradient now' (c19Bond g (i, d)) i)
        (atSite (c19DirectionalState g a now') i) +
        pair (endpointGradient now' (c19Bond g (i, d))
          (g.neighbor i d))
          (atSite (c19DirectionalState g a now') (g.neighbor i d))
    rw [heS, heT, hdS, hdT]
  have hk : c19KinematicEdge g a old now (i, d) =
      c19KinematicEdge g a old' now' (i, d) := by
    simp only [c19KinematicEdge]
    rw [hoS, hoT, hnS, hnT]
  simp only [c19SpatialFluxTensor, c19MomentumLink]
  rw [hp, hk]

/-- Concrete exact stress transfer from a finite periodic native field to
the infinite C19 cover. -/
theorem periodic_spatial_flux_lift (L : ℕ) (h : ℝ) (a b : Fin 3)
    (old now : State (PeriodicCubicSite L))
    (i : InfiniteCubicSite) (d : C19Neighbor) :
    c19SpatialFluxTensor h infiniteC19Geometry
      (pullState (periodicProjection L) old)
      (pullState (periodicProjection L) now) a b (i, d) =
      c19SpatialFluxTensor h (periodicC19Geometry L)
        old now a b (periodicProjection L i, d) := by
  exact spatial_flux_tensor_pull infiniteC19Geometry
    (periodicC19Geometry L) (periodicProjection L)
    (periodic_projection_neighbors L) h a b old now i d

/-- A finite-volume stress measurement equals the infinite live-field stress
on an interior link for as long as the two initial layers agree over the
required growing C19 domain of dependence. This is an exact discrete bridge;
it does not assume a continuum Euler law. -/
theorem infinite_to_periodic_stress_window (L : ℕ) [NeZero L]
    (h : ℝ) (u : ℕ → VectorLayer InfiniteCubicSite)
    (q : ℕ → State (PeriodicCubicSite L))
    (R : ℕ → InfiniteCubicSite → Prop)
    (hu : VectorHistoryEvolves infiniteC19Geometry h u)
    (hq : ∀ m, LeanGauge.advance h (c19Bond (periodicC19Geometry L))
      (q m) (q (m + 1)) = q (m + 2))
    (hshrink : ∀ m j, R (m + 1) j → R m j)
    (hneighbors : ∀ m j, R (m + 1) j →
      ∀ e, R m (infiniteC19Geometry.neighbor j e))
    (hinit : ∀ j, R 0 j →
      u 0 j = vectorLayer (q 0) (periodicProjection L j) ∧
      u 1 j = vectorLayer (q 1) (periodicProjection L j))
    (n : ℕ) (i : InfiniteCubicSite) (d : C19Neighbor)
    (hi : R (n + 1) i)
    (ht : R (n + 1) (infiniteC19Geometry.neighbor i d))
    (a b : Fin 3) :
    c19SpatialFluxTensor h infiniteC19Geometry
      (stateOfLayer (u n)) (stateOfLayer (u (n + 1))) a b (i, d) =
      c19SpatialFluxTensor h (periodicC19Geometry L)
        (q n) (q (n + 1)) a b (periodicProjection L i, d) := by
  have hm := infinite_to_periodic_finite_window L h u q R hu hq
    hshrink hneighbors hinit
  have h_old (j : InfiniteCubicSite) (hj : R n j) :
      atSite (stateOfLayer (u n)) j =
        atSite (pullState (periodicProjection L) (q n)) j := by
    simpa [atSite, pullState, vectorLayer, stateOfLayer] using (hm n j hj).1
  have h_now (j : InfiniteCubicSite) (hj : R n j) :
      atSite (stateOfLayer (u (n + 1))) j =
        atSite (pullState (periodicProjection L) (q (n + 1))) j := by
    simpa [atSite, pullState, vectorLayer, stateOfLayer] using (hm n j hj).2
  have hp := spatial_flux_tensor_local_congr infiniteC19Geometry h a b
    (stateOfLayer (u n)) (stateOfLayer (u (n + 1)))
    (pullState (periodicProjection L) (q n))
    (pullState (periodicProjection L) (q (n + 1))) i d
    (h_old i (hshrink n i hi))
    (h_old (infiniteC19Geometry.neighbor i d)
      (hshrink n _ ht))
    (h_now i (hshrink n i hi))
    (h_now (infiniteC19Geometry.neighbor i d)
      (hshrink n _ ht))
    (fun e => h_now (infiniteC19Geometry.neighbor i e)
      (hneighbors n i hi e))
    (fun e => h_now
      (infiniteC19Geometry.neighbor
        (infiniteC19Geometry.neighbor i d) e)
      (hneighbors n (infiniteC19Geometry.neighbor i d) ht e))
  exact hp.trans (periodic_spatial_flux_lift L h a b (q n) (q (n + 1)) i d)

end
end FluidComponents
