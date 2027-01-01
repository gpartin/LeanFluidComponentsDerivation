/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.NeighborDynamics
public import C19Core.Extensions.CoarseGraining.AreaConvergence

/-!
Compare one exact live two-field C19 history with its translated copy. This
propagates a two-layer spatial difference while keeping the finite-time
amplitude hypothesis visible. It does not posit a held background.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

#check C19Core.CoarseGraining.vectorForce_lipschitz
#check C19Core.CoarseGraining.native_vector_step
#check C19Core.CoarseGraining.normed_centered_stability

def shiftedLayer {S : Type} (g : C19Lattice S) (d : C19Neighbor)
    (q : VectorLayer S) : VectorLayer S :=
  fun i => q (g.neighbor i d)

/-- The full live V40.5 force is translation-covariant on commuting C19
geometry. No chi component or reciprocal bond force is omitted. -/
theorem vector_force_shift {S : Type} [Fintype S]
    (g : C19Lattice S) (hc : CommutingNeighbors g)
    (d : C19Neighbor) (q : VectorLayer S) :
    vectorForce g (shiftedLayer g d q) =
      shiftedLayer g d (vectorForce g q) := by
  funext i
  rw [vectorForce_eq_patch]
  change patchForce (forcePatch g (shiftedLayer g d q) i) =
    patchForce (forcePatch g q (g.neighbor i d))
  congr 1
  funext n
  cases n with
  | none => rfl
  | some e =>
      change q (g.neighbor (g.neighbor i e) d) =
        q (g.neighbor (g.neighbor i d) e)
      rw [hc i e d]

/-- Translating a full two-layer native recurrence gives another exact
recurrence for the same unchanged action. -/
theorem shifted_vector_step {S : Type} [Fintype S]
    (g : C19Lattice S) (hc : CommutingNeighbors g)
    (d : C19Neighbor) (h : ℝ) (old now next : VectorLayer S)
    (hs : next = verlet (vectorForce g) h now old) :
    shiftedLayer g d next =
      verlet (vectorForce g) h (shiftedLayer g d now) (shiftedLayer g d old) := by
  rw [hs]
  simp only [verlet, vector_force_shift g hc d now]
  funext i
  rfl

/-- Finite-time propagation of the two-initial-layer spatial difference for
an exact freely evolving full Ψ–χ history. The reference amplitude margin
and the smallness condition are explicit; neither is asserted from energy. -/
theorem shifted_history_stability {S : Type} [Fintype S]
    (g : C19Lattice S) (hc : CommutingNeighbors g)
    (M : ℝ) :
    ∃ L ≥ 0, ∀ (d : C19Neighbor) (h B : ℝ) (N : ℕ)
      (q : ℕ → VectorLayer S),
      0 < h → h ≤ 1 → 0 ≤ B →
      (∀ n < N, q (n + 2) = verlet (vectorForce g) h (q (n + 1)) (q n)) →
      (∀ n ≤ N, ‖q (n + 1)‖ ≤ M - 1) →
      ‖centeredPhase h (shiftedLayer g d (q 0)) (shiftedLayer g d (q 1)) -
        centeredPhase h (q 0) (q 1)‖ ≤ B →
      centeredError h L B 0 N ≤ 1 →
      ∀ n ≤ N,
      ‖centeredPhase h (shiftedLayer g d (q n))
          (shiftedLayer g d (q (n + 1))) -
        centeredPhase h (q n) (q (n + 1))‖ ≤
        centeredError h L B 0 n := by
  obtain ⟨L, hL, hLip⟩ := vectorForce_lipschitz M
  refine ⟨L, hL, ?_⟩
  intro d h B N q hh hh1 hB hq href hi hslack
  let native := fun n => centeredPhase h (shiftedLayer g d (q n))
    (shiftedLayer g d (q (n + 1)))
  let ref := fun n => centeredPhase h (q n) (q (n + 1))
  apply normed_centered_stability (vectorForce g) h M L B 0 N
    hh.le hh1 hL hB (by norm_num) (hLip g) native ref (fun _ => 0)
  · intro n hn
    have hs := shifted_vector_step g hc d h (q n) (q (n + 1))
      (q (n + 2)) (hq n hn)
    simpa only [native, Nat.add_assoc, hs] using
      (forcedKick_native (vectorForce g) h hh.ne'
        (shiftedLayer g d (q n)) (shiftedLayer g d (q (n + 1)))).symm
  · intro n hn
    simpa only [ref, Nat.add_assoc, hq n hn] using
      (forcedKick_native (vectorForce g) h hh.ne' (q n) (q (n + 1))).symm
  · exact hi
  · intro n hn
    exact href n hn
  · intro n hn
    simp
  · exact hslack

/-- A genuine State history under the native simultaneous Ψ–χ update
satisfies the vector recurrence used above. -/
theorem native_history_vector_step {S : Type} [Fintype S]
    (g : C19Lattice S) (h : ℝ) (N : ℕ) (history : ℕ → State S)
    (hs : ∀ n < N, history (n + 2) =
      LeanGauge.advance h (c19Bond g) (history n) (history (n + 1))) :
    ∀ n < N,
      vectorLayer (history (n + 2)) =
        verlet (vectorForce g) h (vectorLayer (history (n + 1)))
          (vectorLayer (history n)) := by
  intro n hn
  rw [hs n hn, native_vector_step]
  rfl

/-- The finite-time phase comparison directly bounds both native fields
across each selected C19 bond. Unlike the one-step triangle estimate, this
uses an exponential in physical duration, not a factor per lattice tick. -/
theorem neighbor_history_from_initial_layers {S : Type} [Fintype S]
    (g : C19Lattice S) (hc : CommutingNeighbors g) (M : ℝ) :
    ∃ L ≥ 0, ∀ (d : C19Neighbor) (h B : ℝ) (N : ℕ)
      (q : ℕ → VectorLayer S),
      0 < h → h ≤ 1 → 0 ≤ B →
      (∀ n < N, q (n + 2) = verlet (vectorForce g) h (q (n + 1)) (q n)) →
      (∀ n ≤ N, ‖q (n + 1)‖ ≤ M - 1) →
      ‖centeredPhase h (shiftedLayer g d (q 0)) (shiftedLayer g d (q 1)) -
        centeredPhase h (q 0) (q 1)‖ ≤ B →
      centeredError h L B 0 N ≤ 1 →
      ∀ n ≤ N, ∀ i,
        ‖shiftedLayer g d (q (n + 1)) i - q (n + 1) i‖ ≤
          centeredError h L B 0 n := by
  obtain ⟨L, hL, hs⟩ := shifted_history_stability g hc M
  refine ⟨L, hL, ?_⟩
  intro d h B N q hh hh1 hB hq href hi hslack n hn i
  have hphase := hs d h B N q hh hh1 hB hq href hi hslack n hn
  have hposition :
      ‖shiftedLayer g d (q (n + 1)) - q (n + 1)‖ ≤
        ‖centeredPhase h (shiftedLayer g d (q n))
          (shiftedLayer g d (q (n + 1))) -
          centeredPhase h (q n) (q (n + 1))‖ := by
    exact le_max_left _ _
  exact (norm_le_pi_norm
    (shiftedLayer g d (q (n + 1)) - q (n + 1)) i).trans
    (hposition.trans hphase)

/-- The same finite-time result stated on the original two-field State
history, with χ live at every update and no separately supplied force. -/
theorem native_neighbor_history_bound {S : Type} [Fintype S]
    (g : C19Lattice S) (hc : CommutingNeighbors g) (M : ℝ) :
    ∃ L ≥ 0, ∀ (d : C19Neighbor) (h B : ℝ) (N : ℕ)
      (history : ℕ → State S),
      0 < h → h ≤ 1 → 0 ≤ B →
      (∀ n < N, history (n + 2) =
        LeanGauge.advance h (c19Bond g) (history n) (history (n + 1))) →
      (∀ n ≤ N, ‖vectorLayer (history (n + 1))‖ ≤ M - 1) →
      ‖centeredPhase h
          (shiftedLayer g d (vectorLayer (history 0)))
          (shiftedLayer g d (vectorLayer (history 1))) -
        centeredPhase h (vectorLayer (history 0))
          (vectorLayer (history 1))‖ ≤ B →
      centeredError h L B 0 N ≤ 1 →
      ∀ n ≤ N, ∀ i,
        ‖edgeDifference g (history (n + 1)) i d‖ ≤
          centeredError h L B 0 n := by
  obtain ⟨L, hL, hb⟩ := neighbor_history_from_initial_layers g hc M
  refine ⟨L, hL, ?_⟩
  intro d h B N history hh hh1 hB hs href hi hslack n hn i
  have hq := native_history_vector_step g h N history hs
  have hr := hb d h B N (fun n => vectorLayer (history n)) hh hh1 hB
    hq href hi hslack n hn i
  simpa [edgeDifference, shiftedLayer, vectorLayer] using hr

/-- Bootstrap the amplitude cap from two initial layers relative to any
independently certified exact occupied reference. No reference force is held
or inserted into the native evolution. -/
theorem native_amplitude_from_exact_reference {S : Type} [Fintype S]
    (g : C19Lattice S) (M : ℝ) :
    ∃ L ≥ 0, ∀ (h D : ℝ) (N : ℕ)
      (native ref : ℕ → VectorLayer S),
      0 < h → h ≤ 1 → 0 ≤ D →
      (∀ n < N, native (n + 2) =
        verlet (vectorForce g) h (native (n + 1)) (native n)) →
      (∀ n < N, ref (n + 2) =
        verlet (vectorForce g) h (ref (n + 1)) (ref n)) →
      (∀ n ≤ N, ‖ref (n + 1)‖ ≤ M - 2) →
      ‖centeredPhase h (native 0) (native 1) -
        centeredPhase h (ref 0) (ref 1)‖ ≤ D →
      centeredError h L D 0 N ≤ 1 →
      ∀ n ≤ N, ‖native (n + 1)‖ ≤ M - 1 := by
  obtain ⟨L, hL, hLip⟩ := vectorForce_lipschitz M
  refine ⟨L, hL, ?_⟩
  intro h D N native ref hh hh1 hD hn hr href hi hslack n hnN
  let np := fun k => centeredPhase h (native k) (native (k + 1))
  let rp := fun k => centeredPhase h (ref k) (ref (k + 1))
  have hRef : ∀ k ≤ N, ‖(rp k).1‖ ≤ M - 1 := by
    intro k hk
    exact (href k hk).trans (by linarith)
  have hphase := normed_centered_stability (vectorForce g) h M L D 0 N
    hh.le hh1 hL hD (by norm_num) (hLip g) np rp (fun _ => 0)
    (by
      intro k hk
      simpa only [np, Nat.add_assoc, hn k hk] using
        (forcedKick_native (vectorForce g) h hh.ne'
          (native k) (native (k + 1))).symm)
    (by
      intro k hk
      simpa only [rp, Nat.add_assoc, hr k hk] using
        (forcedKick_native (vectorForce g) h hh.ne'
          (ref k) (ref (k + 1))).symm)
    hi hRef (by intro k hk; simp) hslack n hnN
  have hpos : ‖native (n + 1) - ref (n + 1)‖ ≤
      ‖np n - rp n‖ := le_max_left _ _
  have hmono : centeredError h L D 0 n ≤ centeredError h L D 0 N := by
    unfold centeredError
    have hnn : (n : ℝ) ≤ N := by exact_mod_cast hnN
    gcongr
  have hsmall : ‖native (n + 1) - ref (n + 1)‖ ≤ 1 :=
    (hpos.trans hphase).trans (hmono.trans hslack)
  calc
    ‖native (n + 1)‖ ≤ ‖native (n + 1) - ref (n + 1)‖ +
      ‖ref (n + 1)‖ := by
        conv_lhs => rw [show native (n + 1) =
          (native (n + 1) - ref (n + 1)) + ref (n + 1) by abel]
        exact norm_add_le _ _
    _ ≤ M - 1 := by linarith [href n hnN]

/-- A single theorem combining the reference amplitude bootstrap with the
spatial comparison. All assumptions concern two prepared initial layers, one
independently exact reference orbit, and explicit finite-time smallness; no
per-layer smoothness assumption is supplied for the native history. -/
theorem native_neighbor_from_exact_reference {S : Type} [Fintype S]
    (g : C19Lattice S) (hc : CommutingNeighbors g) (M : ℝ) :
    ∃ Lref ≥ 0, ∃ Lshift ≥ 0,
      ∀ (d : C19Neighbor) (h D B : ℝ) (N : ℕ)
        (history : ℕ → State S) (ref : ℕ → VectorLayer S),
        0 < h → h ≤ 1 → 0 ≤ D → 0 ≤ B →
        (∀ n < N, history (n + 2) =
          LeanGauge.advance h (c19Bond g) (history n) (history (n + 1))) →
        (∀ n < N, ref (n + 2) =
          verlet (vectorForce g) h (ref (n + 1)) (ref n)) →
        (∀ n ≤ N, ‖ref (n + 1)‖ ≤ M - 2) →
        ‖centeredPhase h (vectorLayer (history 0))
            (vectorLayer (history 1)) -
          centeredPhase h (ref 0) (ref 1)‖ ≤ D →
        ‖centeredPhase h
            (shiftedLayer g d (vectorLayer (history 0)))
            (shiftedLayer g d (vectorLayer (history 1))) -
          centeredPhase h (vectorLayer (history 0))
            (vectorLayer (history 1))‖ ≤ B →
        centeredError h Lref D 0 N ≤ 1 →
        centeredError h Lshift B 0 N ≤ 1 →
        ∀ n ≤ N, ∀ i,
          ‖edgeDifference g (history (n + 1)) i d‖ ≤
            centeredError h Lshift B 0 n := by
  obtain ⟨Lref, hLref, hrefBound⟩ := native_amplitude_from_exact_reference g M
  obtain ⟨Lshift, hLshift, hshiftBound⟩ := native_neighbor_history_bound g hc M
  refine ⟨Lref, hLref, Lshift, hLshift, ?_⟩
  intro d h D B N history ref hh hh1 hD hB hhist href hrefM hinit hshift
    hslackRef hslackShift n hn i
  have hq := native_history_vector_step g h N history hhist
  have hAmp := hrefBound h D N (fun k => vectorLayer (history k)) ref
    hh hh1 hD hq href hrefM hinit hslackRef
  exact hshiftBound d h B N history hh hh1 hB hhist hAmp hshift
    hslackShift n hn i

end
end FluidComponents
