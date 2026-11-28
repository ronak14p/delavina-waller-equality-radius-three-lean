-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Contacts

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The contacts of an exterior vertex occupy precisely a cycle vertex and
its two cyclic neighbors. -/
def TripleContact (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (x : V) :=
  ∃ k<n, ∀ i<n, G.Adj x (f i) ↔ i=k ∨ step n true i k

private theorem normalized_triple (hg : G.Connected) (radiusThree : ∀ v, 3≤ecc G v)
    {n f} (p : Layout G n true f) (seven : 7≤n) (maximal : Longest G (n-1))
    (missing : ¬saving G 2) {x : V} (out : x ∉ positions f n)
    (zero : G.Adj x (f 0)) (last : ¬G.Adj x (f (n-1))) :
    ∀ i<n, G.Adj x (f i) ↔ i<3 := by
  let hit := fun i => G.Adj x (f i)
  have claw := noClaw_of_missing hg missing
  have one := (p.hasTwoNeighbors (by omega) claw out zero).resolve_right last
  have tail {j k : ℕ} (jp : 2≤j) (separated : j+2≤k) (kl : k+1<n) (ej : hit j) : ¬hit k :=
    fun ek => p.noIndependentContacts claw (i:=0) (j:=j) (k:=k) (by omega) (by omega) (by omega)
      (by simp [step]; omega) (by simp [step]; omega) (by simp [step]; omega) zero ej ek
  by_cases two : hit 2
  · have cap (k : ℕ) (hk : k<n) (ek : hit k) : k<4 := by
      have nlast : k≠n-1 := fun e => last (e ▸ ek)
      by_contra neg
      exact tail (j:=2) (by omega) (by omega) (by omega) two ek
    have three : ¬hit 3 := by
      intro e3
      apply no_four_contacts hg radiusThree p seven maximal missing out
      intro k hk
      refine ⟨cap k hk,fun h => ?_⟩
      have val : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
      rcases val with rfl|rfl|rfl|rfl <;> assumption
    intro k hk
    constructor
    · intro ek
      have h := cap k hk ek
      have ne : k≠3 := fun e => three (e ▸ ek)
      omega
    · intro small
      have val : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases val with rfl|rfl|rfl <;> assumption
  · obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw,eu,ev,ew⟩ :=
      p.threeContacts (by omega) maximal claw out ⟨0,by omega,zero⟩
    have seed : ∃ j, 3≤j ∧ j<n ∧ hit j := by
      by_contra! none
      have low (t : ℕ) (ht : t<n) (et : hit t) : t≤1 := by
        have ne : t≠2 := fun e => two (e ▸ et)
        by_contra no; exact none t (by omega) ht et
      have := low u hu eu
      have := low v hv ev
      have := low w hw ew
      omega
    let j := Nat.find seed
    have hj : 3≤j ∧ j<n ∧ hit j := Nat.find_spec seed
    have minimal (t : ℕ) (lt : t<j) (lb : 3≤t) (ht : t<n) : ¬hit t :=
      fun e => Nat.find_min seed lt ⟨lb,ht,e⟩
    have previous : ¬hit (j-1) := by
      by_cases eq : j-1=2
      · simpa only [eq] using two
      · exact minimal _ (by omega) (by omega) (by omega)
    have jl : j+1<n := by
      have ne : j≠n-1 := fun eq => last (eq ▸ hj.2.2)
      omega
    have ej1 : hit (j+1) := by
      have eq := p.noIsolated (by omega) claw out hj.2.1 hj.2.2
      simpa [successor,predecessor,show j+1≠n by omega,show j≠0 by omega,previous,hit] using eq
    have room : j+2<n := by
      have neq : j+1≠n-1 := fun e => last (e ▸ ej1)
      omega
    exfalso
    apply no_two_pairs hg radiusThree p seven maximal missing out hj.1 room
    intro k hk
    constructor
    · intro ek
      by_contra! neg
      have notLast : k≠n-1 := fun e => last (e ▸ ek)
      by_cases before : k<j
      · have ne : k≠2 := fun e => two (e ▸ ek)
        exact minimal k before (by omega) hk ek
      · exact tail (j:=j) (by omega) (by omega) (by omega) hj.2.2 ek
    · rintro (rfl|rfl|rfl|rfl) <;> first | exact zero | exact one | exact hj.2.2 | exact ej1

theorem all_triples (hg : G.Connected) (radiusThree : ∀ v, 3≤ecc G v) {n f} (p : Layout G n true f)
    (seven : 7≤n) (maximal : Longest G (n-1)) (missing : ¬saving G 2) {x : V}
    (out : x ∉ positions f n) : TripleContact G n f x := by
  let hit := fun i => G.Adj x (f i)
  have claw := noClaw_of_missing hg missing
  obtain ⟨y,hy,yx⟩ := (p.dominates hg (by omega) maximal claw x).resolve_left out
  obtain ⟨j,hj,rfl⟩ := mem_positions.mp hy
  have blank : ∃ i<n, ¬hit i := by
    by_contra! all
    exact p.noIndependentContacts claw (i:=0) (j:=2) (k:=4) (by omega) (by omega) (by omega)
      (by simp [step]; omega) (by simp [step]; omega) (by simp [step])
      (all 0 (by omega)) (all 2 (by omega)) (all 4 (by omega))
  obtain ⟨k,hk,ek,miss⟩ := contact_start hit ⟨j,hj,yx.symm⟩ blank
  let s := shiftIndex n k
  have zero : s 0=k := by simp [s,shiftIndex,hk]
  have last : s (n-1)=predecessor n k := by unfold s shiftIndex predecessor; split_ifs <;> omega
  have turn := normalized_triple hg radiusThree (p.turn hk) seven maximal missing
    (x:=x) (by rwa [positions_turn hk]) (by change G.Adj x (f (s 0)); rw [zero]; exact ek)
    (by change ¬G.Adj x (f (s (n-1))); rw [last]; exact miss)
  refine ⟨s 1,shiftIndex_lt hk (by omega),fun i hi => ?_⟩
  obtain ⟨u,hu,eq⟩ := shiftIndex_onto hk hi
  rw [← eq,turn u hu,shiftIndex_eq hk hu (by omega),shiftIndex_step hk hu (by omega)]
  simp [step]; omega

#print axioms all_triples
end SquarePeriphery
