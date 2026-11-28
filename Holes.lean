-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Extremal

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

def NoClaw (G : SimpleGraph V) : Prop :=
  ∀ o u v w, u ≠ v → u ≠ w → v ≠ w → G.Adj o u → G.Adj o v → G.Adj o w →
    G.Adj u v ∨ G.Adj u w ∨ G.Adj v w

theorem noClaw_of_missing [Fintype V] (hg : G.Connected) (missing : ¬saving G 2) : NoClaw G := by
  intro o u v w uv uw vw ou ov ow
  by_contra! bad
  obtain ⟨a,b,d⟩ := bad
  apply missing
  apply claw_saving G hg (a:=o) {u,v,w} (by simp [uv,uw,vw])
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  · intro x hx y hy e
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact e.ne rfl | contradiction | exact a e.symm | exact b e.symm | exact d e.symm

theorem shiftIndex_lt {n k i} (hk : k<n) (hi : i<n) : shiftIndex n k i<n := by
  unfold shiftIndex; split <;> omega

theorem positions_turn {n k : ℕ} (hk : k<n) (f : ℕ → V) :
    positions (fun i => f (shiftIndex n k i)) n = positions f n := by
  ext x
  simp only [mem_positions]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨_,shiftIndex_lt hk hi,h⟩
  · rintro ⟨i,hi,h⟩
    let j := if k ≤ i then i-k else n-k+i
    have lt : j<n := by dsimp [j]; split <;> omega
    have eq : shiftIndex n k j=i := by unfold shiftIndex j; split_ifs <;> omega
    exact ⟨j,lt,by simpa only [eq] using h⟩

theorem Layout.hasTwoNeighbors {n f} (p : Layout G n true f) (six : 5≤n)
    (claw : NoClaw G) {x : V} (out : x ∉ positions f n) (atZero : G.Adj x (f 0)) :
    G.Adj x (f 1) ∨ G.Adj x (f (n-1)) := by
  have diff (i : ℕ) (hi : i<n) : x ≠ f i :=
    fun h => out (mem_positions.mpr ⟨i,hi,h.symm⟩)
  have endEdge := (p.edge 0 (by omega) (n-1) (by omega)).mpr (by simp [step]; omega)
  have other : f 1 ≠ f (n-1) := fun e => by
    have := p.inj 1 (by omega) (n-1) (by omega) e; omega
  have h := claw (f 0) x (f 1) (f (n-1)) (diff _ (by omega)) (diff _ (by omega)) other
    atZero.symm (p.consecutive (i:=0) (by omega)) endEdge
  rcases h with h | h | h
  · exact .inl h
  · exact .inr h
  · have step' := (p.edge 1 (by omega) (n-1) (by omega)).mp h
    unfold step at step'; omega

/-- An outsider cannot have its only contacts at the two ends of the
linearized cycle. Deleting either one allows the other to extend a path. -/
theorem Layout.meetsMiddle {n f} (p : Layout G n true f) (six : 5≤n)
    (maximal : Longest G (n-1)) {x : V} (out : x ∉ positions f n)
    (contact : ∃ i < n, G.Adj (f i) x) :
    ∃ i < n, 0 < i ∧ i+1<n ∧ G.Adj (f i) x := by
  by_contra! none
  obtain ⟨i,hi,e⟩ := contact
  have first_or_last : i=0 ∨ i=n-1 := by
    by_contra! no
    exact none i hi (by omega) (by omega) e
  have impossible {g : ℕ → V} (q : Layout G n true g) (outside : x ∉ positions g n)
      (edge : G.Adj (g (n-1)) x)
      (miss : ∀ j<n, 0 < j → j+1<n → ¬G.Adj (g j) x) : False := by
    have path := q.pathPart 1 (n-1) (by omega) (.inr (by omega))
    have outside' : x ∉ positions (fun j => g (1+j)) (n-1) := by
      intro h; obtain ⟨j,hj,eq⟩ := mem_positions.mp h
      exact outside (mem_positions.mpr ⟨_,by omega,eq⟩)
    have extension := path.addLast outside' false (by simp) (fun j hj => by
      simp only [Bool.false_eq_true,false_and,or_false]
      constructor
      · intro adj
        by_contra neg
        exact miss _ (by omega) (by omega) (by omega) adj
      · intro eq
        simpa only [(by omega : 1+j=n-1)] using edge)
    have := maximal _ _ extension
    omega
  rcases first_or_last with rfl | rfl
  · have outside' : x ∉ positions (fun j => f (n-1-j)) n := by
      intro h; obtain ⟨j,hj,eq⟩ := mem_positions.mp h
      exact out (mem_positions.mpr ⟨_,by omega,eq⟩)
    exact impossible p.reverse outside' (by simpa using e)
      (fun j hj hp he => none _ (by omega) (by omega) (by omega))
  · exact impossible p out e none

theorem Layout.twoNonadjacent {n f} (p : Layout G n true f) (six : 5≤n)
    (maximal : Longest G (n-1)) (claw : NoClaw G) {x : V}
    (out : x ∉ positions f n) (touch : ∃ i<n, G.Adj x (f i)) :
    ∃ a ∈ positions f n, ∃ b ∈ positions f n, a≠b ∧ ¬G.Adj a b ∧ G.Adj x a ∧ G.Adj x b := by
  obtain ⟨k,hk,ek⟩ := touch
  let g := fun i => f (shiftIndex n k i)
  have q : Layout G n true g := p.turn hk
  have setEq : positions g n = positions f n := positions_turn hk f
  have out' : x ∉ positions g n := setEq ▸ out
  have zero : G.Adj x (g 0) := by simpa [g,shiftIndex,hk] using ek
  have go {h : ℕ → V} (layout : Layout G n true h) (eqSet : positions h n = positions f n)
      (e0 : G.Adj x (h 0)) (eL : G.Adj x (h (n-1))) :
      ∃ a ∈ positions f n, ∃ b ∈ positions f n, a≠b ∧ ¬G.Adj a b ∧ G.Adj x a ∧ G.Adj x b := by
    have hout : x ∉ positions h n := eqSet ▸ out
    obtain ⟨j,hj,lo,up,ej⟩ := layout.meetsMiddle six maximal hout ⟨0,by omega,e0.symm⟩
    have idx (i : ℕ) (lt : i<n) : h i ∈ positions f n := eqSet ▸ mem_positions.mpr ⟨i,lt,rfl⟩
    have pair (i : ℕ) (lt : i<n) (diff : j ≠ i) (non : ¬step n true j i) (ei : G.Adj x (h i)) :=
      And.intro (fun e : h j=h i => diff (layout.inj _ hj _ lt e))
        (And.intro (fun e => non ((layout.edge _ hj _ lt).mp e)) (And.intro ej.symm ei))
    by_cases h1 : j=1
    · exact ⟨_,idx j hj,_,idx (n-1) (by omega),pair _ (by omega) (by omega) (by unfold step; omega) eL⟩
    · exact ⟨_,idx j hj,_,idx 0 (by omega),pair _ (by omega) (by omega) (by unfold step; omega) e0⟩
  rcases q.hasTwoNeighbors six claw out' zero with next | prev
  · have turned := q.turn (k:=1) (by omega)
    exact go turned ((positions_turn (k:=1) (by omega) g).trans setEq)
      (by simpa [shiftIndex,show 1<n by omega] using next)
      (by simpa [shiftIndex,show n-1+1=n by omega] using zero)
  · exact go q setEq zero prev

theorem Layout.dominates [Fintype V] (hg : G.Connected) {n f} (p : Layout G n true f)
    (six : 5≤n) (maximal : Longest G (n-1)) (claw : NoClaw G) :
    ∀ y, covered G (positions f n) y := by
  intro y
  by_contra no
  have start : covered G (positions f n) (f 0) := .inl (mem_positions.mpr ⟨0,by omega,rfl⟩)
  obtain ⟨x,z,hx,hz,xz⟩ := crosses G hg start no
  have outside : x ∉ positions f n := fun h => hz (.inr ⟨_,h,xz⟩)
  obtain ⟨a,ha,ax⟩ := hx.resolve_left outside
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp ha
  obtain ⟨u,hu,v,hv,uv,miss,xu,xv⟩ := p.twoNonadjacent six maximal claw outside ⟨i,hi,ax.symm⟩
  have zu : z ≠ u := fun e => hz (.inl (e ▸ hu))
  have zv : z ≠ v := fun e => hz (.inl (e ▸ hv))
  rcases claw x z u v zu zv uv xz xu xv with h|h|h
  · exact hz (.inr ⟨u,hu,h.symm⟩)
  · exact hz (.inr ⟨v,hv,h.symm⟩)
  · exact miss h

#print axioms Layout.dominates
end SquarePeriphery
