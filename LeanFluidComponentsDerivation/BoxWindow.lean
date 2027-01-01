/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.LocalStressTransfer

/-!
An explicit nonempty cube window for the exact finite-speed field and stress
theorems. One C19 step changes each integer coordinate by at most one.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

def boxWindow (K n : ℕ) (i : InfiniteCubicSite) : Prop :=
  ∀ a : Fin 3, |i a| ≤ (K : ℤ) - n

private theorem c19_coord_abs_le_one (a : Fin 3) (d : C19Neighbor) :
    |c19Coord a d| ≤ (1 : ℤ) := by
  fin_cases a <;> fin_cases d <;> norm_num [c19Coord]

theorem box_window_shrinks (K n : ℕ) (i : InfiniteCubicSite)
    (hi : boxWindow K (n + 1) i) : boxWindow K n i := by
  intro a
  have h := hi a
  dsimp [boxWindow] at hi
  omega

theorem box_window_neighbors (K n : ℕ) (i : InfiniteCubicSite)
    (hi : boxWindow K (n + 1) i) (d : C19Neighbor) :
    boxWindow K n (infiniteC19Geometry.neighbor i d) := by
  intro a
  have h := hi a
  have hc := c19_coord_abs_le_one a d
  have ha := abs_add_le (i a) (c19Coord a d)
  change |i a + c19Coord a d| ≤ (K : ℤ) - n
  omega

theorem box_window_origin (K n : ℕ) (hn : n ≤ K) :
    boxWindow K n (fun _ => 0) := by
  intro a
  simp only [abs_zero]
  exact Int.sub_nonneg.mpr (by exact_mod_cast hn)

/-- A periodic box wider than the diameter of the observation window does
not identify two distinct sites of that window. -/
theorem periodic_projection_injective_on_box (L K : ℕ) [NeZero L]
    (hwidth : 2 * K < L) (i j : InfiniteCubicSite)
    (hi : boxWindow K 0 i) (hj : boxWindow K 0 j)
    (heq : periodicProjection L i = periodicProjection L j) : i = j := by
  funext a
  have hc : (i a : ZMod L) = (j a : ZMod L) := congrFun heq a
  have hdvd : (L : ℤ) ∣ j a - i a :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (i a) (j a) L).mp hc
  have hia := hi a
  have hja := hj a
  have hia' : -(K : ℤ) ≤ i a ∧ i a ≤ K :=
    abs_le.mp (by simpa [boxWindow] using hia)
  have hja' : -(K : ℤ) ≤ j a ∧ j a ≤ K :=
    abs_le.mp (by simpa [boxWindow] using hja)
  have hwidth' : (2 : ℤ) * K < L := by exact_mod_cast hwidth
  have hpos : (0 : ℤ) < L := by omega
  have hdiff : |j a - i a| < (L : ℤ) :=
    abs_lt.mpr ⟨by omega, by omega⟩
  have hdiffNat : (j a - i a).natAbs < (L : ℤ).natAbs := by
    simp only [Int.abs_eq_natAbs] at hdiff
    exact_mod_cast hdiff
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hdiffNat
  omega

def boxEmbedding (L K : ℕ) :
    {i : InfiniteCubicSite // boxWindow K 0 i} → PeriodicCubicSite L :=
  fun i => periodicProjection L i.1

theorem box_embedding_injective (L K : ℕ) [NeZero L]
    (hwidth : 2 * K < L) : Function.Injective (boxEmbedding L K) := by
  intro i j hij
  apply Subtype.ext
  exact periodic_projection_injective_on_box L K hwidth i.1 j.1
    i.2 j.2 hij

/-- Every infinite pair of initial native fields has an exact finite-periodic
preparation on a box smaller than half the periodic side. Outside the box the
state is filled by a declared default; no field is held during evolution. -/
def periodicPreparation (L K : ℕ) (u : VectorLayer InfiniteCubicSite) :
    State (PeriodicCubicSite L) :=
  stateOfLayer (Function.extend (boxEmbedding L K)
    (fun i => u i.1) (fun _ => (0, 0)))

theorem periodic_preparation_matches (L K : ℕ) [NeZero L]
    (hwidth : 2 * K < L) (u : VectorLayer InfiniteCubicSite)
    (i : InfiniteCubicSite) (hi : boxWindow K 0 i) :
    vectorLayer (periodicPreparation L K u) (periodicProjection L i) =
      u i := by
  change Function.extend (boxEmbedding L K) (fun j => u j.1)
    (fun _ => (0, 0)) (boxEmbedding L K ⟨i, hi⟩) = u i
  exact (box_embedding_injective L K hwidth).extend_apply
    (fun j => u j.1) (fun _ => (0, 0)) ⟨i, hi⟩

/-- A genuine free finite-lattice run from any two prepared layers. -/
def periodicRun (L : ℕ) [NeZero L] (h : ℝ)
    (q0 q1 : State (PeriodicCubicSite L)) :
    ℕ → State (PeriodicCubicSite L) :=
  fun n => (Nat.rec (motive := fun _ =>
    State (PeriodicCubicSite L) × State (PeriodicCubicSite L)) (q0, q1)
    (fun _ (p : State (PeriodicCubicSite L) × State (PeriodicCubicSite L)) => (p.2,
      LeanGauge.advance h (c19Bond (periodicC19Geometry L)) p.1 p.2)) n).1

theorem periodic_run_zero (L : ℕ) [NeZero L] (h : ℝ)
    (q0 q1 : State (PeriodicCubicSite L)) :
    periodicRun L h q0 q1 0 = q0 := rfl

theorem periodic_run_one (L : ℕ) [NeZero L] (h : ℝ)
    (q0 q1 : State (PeriodicCubicSite L)) :
    periodicRun L h q0 q1 1 = q1 := rfl

theorem periodic_run_step (L : ℕ) [NeZero L] (h : ℝ)
    (q0 q1 : State (PeriodicCubicSite L)) (n : ℕ) :
    LeanGauge.advance h (c19Bond (periodicC19Geometry L))
      (periodicRun L h q0 q1 n) (periodicRun L h q0 q1 (n + 1)) =
      periodicRun L h q0 q1 (n + 2) := by
  simp only [periodicRun]

/-- An explicit interior stress observation after n ticks: a box whose
integer radius is at least n+2 protects the origin link from its boundary.
The only preparation requirement is exact agreement of the two initial
field layers inside that box. -/
theorem box_stress_origin_exact (L K n : ℕ) [NeZero L]
    (h : ℝ) (u : ℕ → VectorLayer InfiniteCubicSite)
    (q : ℕ → State (PeriodicCubicSite L))
    (hu : VectorHistoryEvolves infiniteC19Geometry h u)
    (hq : ∀ m, LeanGauge.advance h (c19Bond (periodicC19Geometry L))
      (q m) (q (m + 1)) = q (m + 2))
    (hinit : ∀ j, boxWindow K 0 j →
      u 0 j = vectorLayer (q 0) (periodicProjection L j) ∧
      u 1 j = vectorLayer (q 1) (periodicProjection L j))
    (hn : n + 2 ≤ K) (d : C19Neighbor) (a b : Fin 3) :
    c19SpatialFluxTensor h infiniteC19Geometry
      (stateOfLayer (u n)) (stateOfLayer (u (n + 1))) a b
      ((fun _ => 0), d) =
      c19SpatialFluxTensor h (periodicC19Geometry L)
        (q n) (q (n + 1)) a b
        (periodicProjection L (fun _ => 0), d) := by
  let origin : InfiniteCubicSite := fun _ => 0
  have hwide : boxWindow K (n + 2) origin := box_window_origin K (n + 2) hn
  have hs : boxWindow K (n + 1) origin :=
    box_window_shrinks K (n + 1) origin hwide
  have ht : boxWindow K (n + 1) (infiniteC19Geometry.neighbor origin d) :=
    box_window_neighbors K (n + 1) origin hwide d
  exact infinite_to_periodic_stress_window L h u q (boxWindow K)
    hu hq (box_window_shrinks K) (box_window_neighbors K)
    hinit n origin d hs ht a b

/-- The finite comparison history required by the window theorem can always
be constructed from the two actual infinite initial layers. Both prepared
fields then evolve freely under the unchanged two-field action. -/
theorem box_stress_origin_from_prepared (L K n : ℕ) [NeZero L]
    (hwidth : 2 * K < L) (h : ℝ)
    (u : ℕ → VectorLayer InfiniteCubicSite)
    (hu : VectorHistoryEvolves infiniteC19Geometry h u)
    (hn : n + 2 ≤ K) (d : C19Neighbor) (a b : Fin 3) :
    ∃ q : ℕ → State (PeriodicCubicSite L),
      (∀ m, LeanGauge.advance h (c19Bond (periodicC19Geometry L))
        (q m) (q (m + 1)) = q (m + 2)) ∧
      c19SpatialFluxTensor h infiniteC19Geometry
        (stateOfLayer (u n)) (stateOfLayer (u (n + 1))) a b
        ((fun _ => 0), d) =
      c19SpatialFluxTensor h (periodicC19Geometry L)
        (q n) (q (n + 1)) a b
        (periodicProjection L (fun _ => 0), d) := by
  let q0 := periodicPreparation L K (u 0)
  let q1 := periodicPreparation L K (u 1)
  let q := periodicRun L h q0 q1
  refine ⟨q, periodic_run_step L h q0 q1, ?_⟩
  apply box_stress_origin_exact L K n h u q hu
    (periodic_run_step L h q0 q1) ?_ hn d a b
  intro j hj
  constructor
  · simpa [q, q0, periodic_run_zero] using
      (periodic_preparation_matches L K hwidth (u 0) j hj).symm
  · simpa [q, q1, periodic_run_one] using
      (periodic_preparation_matches L K hwidth (u 1) j hj).symm

end
end FluidComponents
