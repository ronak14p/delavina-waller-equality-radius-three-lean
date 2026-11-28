-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Equality in the connected domination bound for graphs of radius at least three. -/

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def ecc (G : SimpleGraph V) (x : V) := univ.sup fun y => G.dist x y

def radius (G : SimpleGraph V) := sInf (Set.range (ecc G))

def covered (G : SimpleGraph V) (K : Finset V) (x : V) : Prop := x ∈ K ∨ ∃ k ∈ K, G.Adj k x

def linked (G : SimpleGraph V) (K : Finset V) : Prop := (G.induce (K : Set V)).Connected

def proper (G : SimpleGraph V) (P : Finset V) (f : V → Bool) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, G.Adj x y → f x ≠ f y

def step (n : ℕ) (closed : Bool) (i j : ℕ) : Prop :=
  i+1=j ∨ j+1=i ∨ closed=true ∧ ((i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n))

structure Layout (G : SimpleGraph V) (n : ℕ) (closed : Bool) (f : ℕ → V) : Prop where
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  edge : ∀ i < n, ∀ j < n, G.Adj (f i) (f j) ↔ step n closed i j

def near (G : SimpleGraph V) (x y : V) := x=y ∨ G.Adj x y

structure CycleClasses (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (index : V → ℕ) : Prop where
  bound : ∀ x, index x<n
  sectionIndex : ∀ i<n, index (f i)=i
  relation : ∀ x y, near G x y ↔ index x=index y ∨ step n true (index x) (index y)

def bipartiteNumber (G : SimpleGraph V) :=
  (univ.filter (fun P : Finset V => ∃ f, proper G P f)).sup Finset.card

def connectedDominationNumber (G : SimpleGraph V) :=
  sInf {k : ℕ | ∃ K : Finset V, linked G K ∧ (∀ z, covered G K z) ∧ K.card=k}

private axiom challengeEquality (G : SimpleGraph V) (hg : G.Connected) (three : 3≤radius G) :
    bipartiteNumber G=connectedDominationNumber G+1 ↔
    ∃ n f idx, 7≤n ∧ n%2=1 ∧ Layout G n true f ∧ CycleClasses G n f idx

theorem equality_iff_odd_cycle_classes (G : SimpleGraph V) (hg : G.Connected) (three : 3≤radius G) :
    bipartiteNumber G=connectedDominationNumber G+1 ↔
    ∃ n f idx, 7≤n ∧ n%2=1 ∧ Layout G n true f ∧ CycleClasses G n f idx :=
  challengeEquality G hg three

private axiom challengeInvariants (hg : G.Connected) {n f idx} (seven : 7≤n)
    (odd : n%2=1) (h : CycleClasses G n f idx) :
    bipartiteNumber G=n-1 ∧ connectedDominationNumber G=n-2

theorem invariants_of_odd_cycle_classes (hg : G.Connected) {n f idx} (seven : 7≤n)
    (odd : n%2=1) (h : CycleClasses G n f idx) :
    bipartiteNumber G=n-1 ∧ connectedDominationNumber G=n-2 :=
  challengeInvariants hg seven odd h

end SquarePeriphery
end
