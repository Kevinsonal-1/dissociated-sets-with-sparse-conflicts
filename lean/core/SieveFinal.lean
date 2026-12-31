import SieveScalar
import Quant

namespace GN53.Full.Sieve
noncomputable section
open Filter
variable {B : ℕ}

/-- Feed the uniform fixed-subset estimate into the numerical sieve. -/
theorem concentration (hb : 1 ≤ B) : Concentration B := by
  have hb' : 1 < B+1 := by omega
  unfold Concentration
  filter_upwards [Clamp.reserves hb 0,Peel.eventual_bound hb' (coeff_pos hb),
    eventually_ge_atTop (64*B)] with t hr hf ht
  intro R hs hy hm
  exact Clamp.regular_bound hb ht hs hy hm (by positivity) (Real.exp_pos _).le hf hr

theorem scalar_closed (hb : 1 ≤ B) : Ledger.ScalarSieve B :=
  scalar hb (concentration hb)

theorem supply_closed (hb : 1 ≤ B) : Supply B :=
  Ledger.supply hb (scalar_closed hb)

theorem reduction_closed (hb : 1 ≤ B) (C : ℕ) : Reduction B C :=
  reduction hb (concentration hb) C

#print axioms concentration
#print axioms scalar_closed
#print axioms supply_closed
#print axioms reduction_closed
end
end GN53.Full.Sieve
