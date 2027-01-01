/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.OccupiedCarrier

/-!
Locality of the complete V40.5 two-field force and centered update. This is
the exact finite-window interface needed before comparing an infinite moving
profile with a finite periodic stress theorem. No boundary equivalence is
assumed beyond the explicitly matched C19 neighborhood.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

#check C19Core.CoarseGraining.vectorForce
#check C19Core.CoarseGraining.native_vector_step

/-- The full local and reciprocal bond force agrees at matched sites when
both native field families agree at the center and every C19 neighbor. -/
theorem vector_force_local_transfer {S T : Type}
    (g : C19Lattice S) (g' : C19Lattice T) (f : S → T)
    (q : VectorLayer S) (r : VectorLayer T) (i : S)
    (hc : q i = r (f i))
    (hn : ∀ d : C19Neighbor,
      q (g.neighbor i d) = r (g'.neighbor (f i) d)) :
    vectorForce g q i = vectorForce g' r (f i) := by
  have hst : vectorStencil g (channels ∘ q) i =
      vectorStencil g' (channels ∘ r) (f i) := by
    unfold vectorStencil
    apply Finset.sum_congr rfl
    intro d _
    simp only [Function.comp_apply]
    rw [hn d, hc]
  simp only [vectorForce]
  rw [hc, hst]

/-- One complete synchronous action-derived step transfers across the same
local window when both committed layers match at the center and the current
layer matches on the full C19 neighborhood. -/
theorem native_step_local_transfer {S T : Type} [Fintype S] [Fintype T]
    (g : C19Lattice S) (g' : C19Lattice T) (f : S → T)
    (h : ℝ) (old now : State S) (old' now' : State T) (i : S)
    (ho : atSite old i = atSite old' (f i))
    (hc : atSite now i = atSite now' (f i))
    (hn : ∀ d : C19Neighbor,
      atSite now (g.neighbor i d) =
        atSite now' (g'.neighbor (f i) d)) :
    atSite (LeanGauge.advance h (c19Bond g) old now) i =
      atSite (LeanGauge.advance h (c19Bond g') old' now') (f i) := by
  have hs := congrArg (fun q : VectorLayer S => q i)
    (native_vector_step g h old now)
  have ht := congrArg (fun q : VectorLayer T => q (f i))
    (native_vector_step g' h old' now')
  simp only [vectorLayer, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hs ht
  rw [hs, ht, hc, ho]
  have hf : vectorForce g (atSite now) i =
      vectorForce g' (atSite now') (f i) :=
    vector_force_local_transfer g g' f (atSite now) (atSite now') i hc hn
  rw [hf]

/-- The pointwise local recurrence shared by finite periodic native histories
and any compatible infinite-volume C19 vector history. -/
def VectorHistoryEvolves {S : Type} (g : C19Lattice S) (h : ℝ)
    (u : ℕ → VectorLayer S) : Prop :=
  ∀ n i, u (n + 2) i =
    2 • u (n + 1) i - u n i + h ^ 2 • vectorForce g (u (n + 1)) i

/-- Every freely evolved finite native action history satisfies the generic
local recurrence used by the finite-speed transfer theorem. -/
theorem native_history_vector_evolves {S : Type} [Fintype S]
    (g : C19Lattice S) (h : ℝ) (q : ℕ → State S)
    (hq : ∀ n, LeanGauge.advance h (c19Bond g) (q n) (q (n + 1)) =
      q (n + 2)) :
    VectorHistoryEvolves g h (fun n => vectorLayer (q n)) := by
  intro n i
  have hs := congrArg (fun u : VectorLayer S => u i)
    (native_vector_step g h (q n) (q (n + 1)))
  rw [hq n] at hs
  simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] using hs

/-- An exact finite-speed domain-of-dependence theorem. The observation
windows may shrink by one C19 neighbor shell each tick. If the two initial
layers agree on the largest window, the live Psi--chi histories agree on all
later interior windows. No continuum or boundary approximation is used. -/
theorem vector_history_finite_speed_transfer {S T : Type}
    (g : C19Lattice S) (g' : C19Lattice T) (f : S → T)
    (h : ℝ) (u : ℕ → VectorLayer S) (v : ℕ → VectorLayer T)
    (R : ℕ → S → Prop)
    (hmap : ∀ i d, f (g.neighbor i d) = g'.neighbor (f i) d)
    (hshrink : ∀ n i, R (n + 1) i → R n i)
    (hneighbors : ∀ n i, R (n + 1) i →
      ∀ d, R n (g.neighbor i d))
    (hu : VectorHistoryEvolves g h u)
    (hv : VectorHistoryEvolves g' h v)
    (hinit : ∀ i, R 0 i → u 0 i = v 0 (f i) ∧
      u 1 i = v 1 (f i)) :
    ∀ n i, R n i → u n i = v n (f i) ∧
      u (n + 1) i = v (n + 1) (f i) := by
  intro n
  induction n with
  | zero =>
      intro i hi
      exact hinit i hi
  | succ n ih =>
      intro i hi
      have hj := hshrink n i hi
      have hp := ih i hj
      have hnb (d : C19Neighbor) :
          u (n + 1) (g.neighbor i d) =
            v (n + 1) (g'.neighbor (f i) d) := by
        simpa only [hmap i d] using (ih (g.neighbor i d)
          (hneighbors n i hi d)).2
      have hf := vector_force_local_transfer g g' f
        (u (n + 1)) (v (n + 1)) i hp.2 hnb
      constructor
      · exact hp.2
      · rw [hu n i, hv n (f i), hp.1, hp.2, hf]

end
end FluidComponents
