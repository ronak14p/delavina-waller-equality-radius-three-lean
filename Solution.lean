-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Converse

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
variable {V : Type*} [Fintype V]

/-- At radius at least three the equality graphs of the connected domination bound
are exactly the clique blow-ups of odd cycles of length at least seven. -/
theorem equality_iff_odd_cycle_classes (G : SimpleGraph V) (hg : G.Connected) (three : 3≤radius G) :
    bipartiteNumber G=connectedDominationNumber G+1 ↔
    ∃ n f idx, 7≤n ∧ n%2=1 ∧ Layout G n true f ∧ CycleClasses G n f idx := by
  refine ⟨structure_of_equality_radius_three G hg three, ?_⟩
  rintro ⟨n,f,idx,seven,odd,_,h⟩
  obtain ⟨hb,hd⟩ := invariants_of_odd_cycle_classes hg seven odd h
  omega

#print axioms equality_iff_odd_cycle_classes
#print axioms invariants_of_odd_cycle_classes
end SquarePeriphery
