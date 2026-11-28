-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*}
variable [Fintype V]
def ecc (G : SimpleGraph V) (x : V) := univ.sup fun y => G.dist x y
def diam (G : SimpleGraph V) := univ.sup (ecc G)
theorem ecc_le_diam (G : SimpleGraph V) (u : V) : ecc G u ≤ diam G :=
  le_sup (f := ecc G) (mem_univ u)

theorem attains {W : Type*} [Fintype W] [Nonempty W] (f : W → ℕ) : ∃ v, f v = univ.sup f := by
  obtain ⟨v,hv,hmax⟩ := (univ : Finset W).exists_max_image f univ_nonempty
  exact ⟨v,le_antisymm (le_sup hv) (Finset.sup_le hmax)⟩

end SquarePeriphery
