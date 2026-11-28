-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Shortening

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

def successor (n i : ℕ) := if i+1=n then 0 else i+1
def predecessor (n i : ℕ) := if i=0 then n-1 else i-1

theorem Layout.noIsolated {n f} (p : Layout G n true f) (six : 5≤n) (claw : NoClaw G)
    {x : V} (out : x ∉ positions f n) {i : ℕ} (hi : i<n) (hit : G.Adj x (f i)) :
    G.Adj x (f (successor n i)) ∨ G.Adj x (f (predecessor n i)) := by
  have out' : x ∉ positions (fun j => f (shiftIndex n i j)) n := by rwa [positions_turn hi]
  have e0 : shiftIndex n i 0=i := by simp [shiftIndex,hi]
  have e1 : shiftIndex n i 1=successor n i := by unfold shiftIndex successor; split_ifs <;> omega
  have eL : shiftIndex n i (n-1)=predecessor n i := by unfold shiftIndex predecessor; split_ifs <;> omega
  have h := (p.turn hi).hasTwoNeighbors six claw out' (by simpa only [e0] using hit)
  simpa only [e1,eL] using h

theorem Layout.threeContacts {n f} (p : Layout G n true f) (six : 5≤n)
    (maximal : Longest G (n-1)) (claw : NoClaw G) {x : V} (out : x ∉ positions f n)
    (touch : ∃ i<n, G.Adj x (f i)) :
    ∃ i<n, ∃ j<n, ∃ k<n, i≠j ∧ i≠k ∧ j≠k ∧ G.Adj x (f i) ∧ G.Adj x (f j) ∧ G.Adj x (f k) := by
  obtain ⟨u,hu,v,hv,diff,non,xu,xv⟩ := p.twoNonadjacent six maximal claw out touch
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_positions.mp hv
  have choose (k : ℕ) (hk : k<n) (ep : step n true i k) (xk : G.Adj x (f k)) :=
    let edge := (p.edge i hi k hk).mpr ep
    And.intro (fun e : i=k => edge.ne (congrArg f e))
      (And.intro (fun e : j=k => non (e ▸ edge)) xk)
  refine ⟨i,hi,j,hj,?_⟩
  have ij : i≠j := fun e => diff (congrArg f e)
  rcases p.noIsolated six claw out hi xu with h|h
  · have k := choose (successor n i) (by unfold successor; split <;> omega)
      (by unfold successor; split <;> simp [step]; omega) h
    exact ⟨_,by unfold successor; split <;> omega,ij,k.1,k.2.1,xu,xv,k.2.2⟩
  · have k := choose (predecessor n i) (by unfold predecessor; split <;> omega)
      (by unfold predecessor; split <;> simp [step] <;> omega) h
    exact ⟨_,by unfold predecessor; split <;> omega,ij,k.1,k.2.1,xu,xv,k.2.2⟩

theorem Layout.noIndependentContacts {n f} (p : Layout G n true f) (claw : NoClaw G)
    {x : V} {i j k : ℕ} (hi : i<n) (hj : j<n) (hk : k<n)
    (ij : i≠j ∧ ¬step n true i j) (ik : i≠k ∧ ¬step n true i k)
    (jk : j≠k ∧ ¬step n true j k)
    (xi : G.Adj x (f i)) (xj : G.Adj x (f j)) (xk : G.Adj x (f k)) : False := by
  have pair {a b : ℕ} (ha : a<n) (hb : b<n) (h : a≠b ∧ ¬step n true a b) :
      f a≠f b ∧ ¬G.Adj (f a) (f b) :=
    ⟨fun e => h.1 (p.inj _ ha _ hb e),fun e => h.2 ((p.edge _ ha _ hb).mp e)⟩
  have u := pair hi hj ij
  have v := pair hi hk ik
  have w := pair hj hk jk
  exact (claw x _ _ _ u.1 v.1 w.1 xi xj xk).elim u.2 (fun h => h.elim v.2 w.2)

theorem contact_start {n : ℕ} (P : ℕ → Prop) (hit : ∃ i<n, P i) (blank : ∃ i<n, ¬P i) :
    ∃ i<n, P i ∧ ¬P (predecessor n i) := by
  by_contra! closed
  have descend {i j : ℕ} (hi : i<n) (hj : j ≤ i) (pi : P i) : P j := by
    induction i with
    | zero =>
      have eq : j=0 := by omega
      exact eq ▸ pi
    | succ i ih =>
      by_cases e : j=i+1
      · exact e ▸ pi
      · have next := closed (i+1) hi pi
        exact ih (by omega) (by omega) (by simpa [predecessor] using next)
  obtain ⟨i,hi,pi⟩ := hit
  obtain ⟨j,hj,pj⟩ := blank
  have zero := descend hi (Nat.zero_le _) pi
  have last := closed 0 (by omega) zero
  exact pj (descend (i:=n-1) (by omega) (by omega) (by simpa [predecessor] using last))

theorem no_two_pairs [Fintype V] (hg : G.Connected) (radiusThree : ∀ v, 3≤ecc G v) {n f}
    (p : Layout G n true f) (seven : 7≤n) (maximal : Longest G (n-1))
    (missing : ¬saving G 2) {x : V} (out : x ∉ positions f n) {j : ℕ}
    (lo : 3≤j) (hi : j+2<n)
    (contacts : ∀ t<n, G.Adj x (f t) ↔ t=0 ∨ t=1 ∨ t=j ∨ t=j+1) : False := by
  let K := positions (fun i => f (3+i)) (n-4)
  have inner := p.pathPart 3 (n-4) (by omega) (.inr (by omega))
  have kept (i : ℕ) (low : 3 ≤ i) (up : i+1<n) : f i ∈ K :=
    mem_positions.mpr ⟨i-3,by omega,congrArg f (by omega : 3+(i-3)=i)⟩
  have xj := (contacts j (by omega)).mpr (by tauto)
  have conn := linked_insert G (K:=K) (inner.prefixLinked (by omega) le_rfl)
    (show covered G K x from .inr ⟨_,kept j lo (by omega),xj.symm⟩)
  have claw := noClaw_of_missing hg missing
  have dom (z : V) : covered G (insert x K) z := by
    by_contra no
    have zx : z≠x := fun e => no (.inl (mem_insert.mpr (.inl e)))
    have zmiss : ¬G.Adj z x := fun e => no (.inr ⟨x,mem_insert_self _ _,e.symm⟩)
    have outz : z ∉ positions f n := by
      intro h
      obtain ⟨i,ii,rfl⟩ := mem_positions.mp h
      by_cases left : i=0 ∨ i=1
      · exact zmiss ((contacts _ ii).mpr (by omega)).symm
      by_cases isTwo : i=2
      · subst i
        exact no (.inr ⟨f 3,mem_insert_of_mem (kept 3 (by omega) (by omega)),
          (p.consecutive (i:=2) (by omega)).symm⟩)
      by_cases last : i+1=n
      · have eq : n-2+1=i := by omega
        exact no (.inr ⟨_,mem_insert_of_mem (kept (n-2) (by omega) (by omega)),eq ▸ p.consecutive (by omega)⟩)
      exact no (.inl (mem_insert_of_mem (kept i (by omega) (by omega))))
    have confined (i : ℕ) (ii : i<n) (edge : G.Adj z (f i)) : i≤2 ∨ i=n-1 := by
      by_contra! h
      exact no (.inr ⟨_,mem_insert_of_mem (kept i (by omega) (by omega)),edge.symm⟩)
    obtain ⟨v,hv,vz⟩ := (p.dominates hg (by omega) maximal claw z).resolve_left outz
    obtain ⟨i,ii,rfl⟩ := mem_positions.mp hv
    obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw,eu,ev,ew⟩ :=
      p.threeContacts (by omega) maximal claw outz ⟨i,ii,vz.symm⟩
    have cu := confined u hu eu
    have cv := confined v hv ev
    have cw := confined w hw ew
    have allThree (a b : ℕ) (ha : ¬G.Adj z (f a)) (hb : ¬G.Adj z (f b)) :
        u≠a ∧ v≠a ∧ w≠a ∧ u≠b ∧ v≠b ∧ w≠b := by
      exact ⟨fun e => ha (e ▸ eu),fun e => ha (e ▸ ev),fun e => ha (e ▸ ew),
        fun e => hb (e ▸ eu),fun e => hb (e ▸ ev),fun e => hb (e ▸ ew)⟩
    have e0 : G.Adj z (f 0) := by
      by_contra neg
      have last : ¬G.Adj z (f (n-1)) := by
        intro e
        have r := p.noIsolated (by omega) claw outz (by omega : n-1<n) e
        have h0 : successor n (n-1)=0 := by unfold successor; split <;> omega
        have hl : predecessor n (n-1)=n-2 := by unfold predecessor; split <;> omega
        rw [h0,hl] at r; have which := confined _ (by omega) (r.resolve_left neg); omega
      have forb := allThree _ _ neg last
      omega
    have e1 : G.Adj z (f 1) := by
      by_contra neg
      have two : ¬G.Adj z (f 2) := by
        intro e
        have r := p.noIsolated (by omega) claw outz (by omega : 2<n) e
        have h3 : successor n 2=3 := by unfold successor; split <;> omega
        rw [h3,show predecessor n 2=1 by rfl] at r
        have which := confined _ (by omega) (r.resolve_right neg); omega
      have forb := allThree _ _ neg two
      omega
    have flank (a b : ℕ) (ha : a<n) (hb : b<n) (za : G.Adj z (f a))
        (xa : G.Adj x (f a)) (ab : step n true a b) (xb : ¬G.Adj x (f b)) : G.Adj z (f b) := by
      have zb : z≠f b := fun e => outz (mem_positions.mpr ⟨_,hb,e.symm⟩)
      have xfb : x≠f b := fun e => out (mem_positions.mpr ⟨_,hb,e.symm⟩)
      exact ((claw (f a) z x (f b) zx zb xfb za.symm xa.symm ((p.edge _ ha _ hb).mpr ab)).resolve_left zmiss).resolve_right xb
    have eL := flank 0 (n-1) (by omega) (by omega) e0 ((contacts _ (by omega)).mpr (by omega))
      (by simp [step]; omega) (fun e => by have := (contacts _ (by omega)).mp e; omega)
    have e2 := flank 1 2 (by omega) (by omega) e1 ((contacts _ (by omega)).mpr (by omega))
      (.inl rfl) (fun e => by have := (contacts _ (by omega)).mp e; omega)
    let k := n-1
    have hk : k<n := by dsimp [k]; omega
    apply no_four_contacts hg radiusThree (p.turn hk) seven maximal missing (x:=z)
      (by rwa [positions_turn hk])
    intro t ht
    have below := shiftIndex_lt hk ht
    constructor
    · intro e
      have inside := confined _ below e
      unfold shiftIndex k at inside
      split_ifs at inside <;> omega
    · intro small
      have labels : shiftIndex n k t=n-1 ∨ shiftIndex n k t=0 ∨ shiftIndex n k t=1 ∨ shiftIndex n k t=2 := by
        unfold shiftIndex k; split_ifs <;> omega
      rcases labels with cut|cut|cut|cut <;> simpa only [cut] using (by first | exact eL | exact e0 | exact e1 | exact e2)
  have lower := p.coreLower (by omega) missing conn dom
  have up := card_insert_le x K
  have size : K.card=n-4 := inner.count
  omega

#print axioms no_two_pairs
end SquarePeriphery
