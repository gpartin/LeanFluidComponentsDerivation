/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.Geometry
public import C19Core.MatterCharge

/-!
Regional phase-charge balance for a freely advanced full two-field layer.
The charge is signed; calling it a nonnegative fluid mass requires a separate
positive-sector theorem.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac

noncomputable section

#check LeanGauge.Matter.continuity
#check LeanGauge.Matter.total_charge

/-- Native signed charge in a finite observation region. -/
def regionCharge {S : Type} (region : Finset S) (h : ℝ)
    (s t : State S) : ℝ :=
  ∑ x ∈ region, LeanGauge.Matter.charge h s t x

/-- Outgoing native phase flux at all sites of a finite region. -/
def regionOutward {S E : Type} [Fintype E] (region : Finset S)
    (s : State S) (b : E → Bond S) : ℝ :=
  ∑ x ∈ region, LeanGauge.Matter.outward s b x

/-- Exact finite-region transport from the full live V3.7 update. -/
theorem region_continuity {S E : Type} [Fintype S] [Fintype E]
    (region : Finset S) (h : ℝ) (hh : h ≠ 0)
    (p s t : State S) (b : E → Bond S)
    (step : t = LeanGauge.advance h b p s) :
    (regionCharge region h s t - regionCharge region h p s) / h +
      regionOutward region s b = 0 := by
  classical
  have hlocal (x : S) (hx : x ∈ region) :=
    LeanGauge.Matter.continuity h hh p s t b step x
  unfold regionCharge regionOutward
  rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun x hx => hlocal x hx)

/-- The same statement on the whole finite lattice uses Core's conserved charge. -/
theorem whole_lattice_charge {S E : Type} [Fintype S] [Fintype E]
    (h : ℝ) (hh : h ≠ 0) (p s t : State S) (b : E → Bond S)
    (step : t = LeanGauge.advance h b p s) :
    regionCharge (Finset.univ : Finset S) h s t =
      regionCharge (Finset.univ : Finset S) h p s := by
  simpa [regionCharge] using
    LeanGauge.Matter.total_charge h hh p s t b step

end
end FluidComponents
