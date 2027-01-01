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

/-- Reversing the ordered time link reverses its signed phase area. -/
theorem phase_cross_swap (u v : ℂ) :
    LeanGauge.Matter.cross v u = -LeanGauge.Matter.cross u v := by
  simp [LeanGauge.Matter.cross, Complex.mul_im]
  ring

/-- The native signed charge is odd under reversal of its two layers. -/
theorem native_charge_swap {S : Type} (h : ℝ) (s t : State S) (x : S) :
    LeanGauge.Matter.charge h t s x =
      -LeanGauge.Matter.charge h s t x := by
  unfold LeanGauge.Matter.charge
  have hsum :
      (∑ i : Fin 3, LeanGauge.Matter.cross (t.psi x i) (s.psi x i)) =
      ∑ i : Fin 3, -LeanGauge.Matter.cross (s.psi x i) (t.psi x i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact phase_cross_swap _ _
  rw [hsum, Finset.sum_neg_distrib]
  ring

theorem region_charge_swap {S : Type} (region : Finset S) (h : ℝ)
    (s t : State S) :
    regionCharge region h t s = -regionCharge region h s t := by
  unfold regionCharge
  have hsum :
      (∑ x ∈ region, LeanGauge.Matter.charge h t s x) =
      ∑ x ∈ region, -LeanGauge.Matter.charge h s t x := by
    apply Finset.sum_congr rfl
    intro x _
    exact native_charge_swap h s t x
  rw [hsum, Finset.sum_neg_distrib]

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
