-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Radius

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V]

/-- Maximum order of an induced subgraph admitting a proper two-coloring. -/
def bipartiteNumber (G : SimpleGraph V) :=
  (univ.filter (fun P : Finset V => ∃ f, proper G P f)).sup Finset.card

/-- The minimum order of a connected dominating set. -/
def connectedDominationNumber (G : SimpleGraph V) :=
  sInf {k : ℕ | ∃ K : Finset V, linked G K ∧ (∀ z, covered G K z) ∧ K.card=k}

/-- Equality in the connected-domination bound at radius at least three
forces a clique blow-up of an odd cycle. -/
theorem structure_of_equality_radius_three (G : SimpleGraph V) (hg : G.Connected) (three : 3≤radius G)
    (eq : bipartiteNumber G=connectedDominationNumber G+1) :
    ∃ n f idx, 7≤n ∧ n%2=1 ∧ Layout G n true f ∧ CycleClasses G n f idx := by
  have missing : ¬saving G 2 := by
    rintro ⟨P,K,col,linkedK,dom,adv⟩
    have small : connectedDominationNumber G ≤ K.card :=
      Nat.sInf_le (show K.card ∈ {k : ℕ | ∃ S : Finset V, linked G S ∧
        (∀ z, covered G S z) ∧ S.card=k} from ⟨K,linkedK,dom,rfl⟩)
    have large : P.card ≤ bipartiteNumber G :=
      le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ P,col⟩)
    omega
  exact radius_classes hg (fun x => three.trans (radius_le G x)) missing

end SquarePeriphery
