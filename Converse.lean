-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Necessity

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private def adjacentClasses (n i : ℕ) : Finset ℕ := {i,successor n i,predecessor n i}

private theorem mem_adjacentClasses {n i j : ℕ} (hi : i<n) (hj : j<n) :
    j ∈ adjacentClasses n i ↔ i=j ∨ step n true i j := by
  simp only [adjacentClasses,mem_insert,mem_singleton,step,successor,predecessor, true_and, eq_self]
  split_ifs <;> omega

private theorem step_next {n i : ℕ} (_hi : i<n) : step n true i (successor n i) := by
  unfold step successor
  split <;> grind

omit [Fintype V] in
private theorem class_independent {n f idx} (h : CycleClasses G n f idx)
    (seven : 7≤n) (A : Finset V) (ind : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) : 2*A.card≤n := by
  let I := A.image idx
  have unique {x y : V} (hx : x∈A) (hy : y∈A) (eq : idx x=idx y) : x=y := by
    exact ((h.relation x y).mpr (.inl eq)).resolve_right (ind x hx y hy)
  have size : I.card=A.card := card_image_iff.mpr (fun _ hx _ hy eq => unique hx hy eq)
  have bounds {i} (hi : i∈I) : i<n := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi; exact h.bound x
  have next_lt {i : ℕ} (hi : i<n) : successor n i<n := by unfold successor; split <;> omega
  let J := I.image (successor n)
  have sizeJ : J.card=I.card := card_image_iff.mpr (by
    intro i hi j hj eq
    have il := bounds hi; have jl := bounds hj
    unfold successor at eq; split_ifs at eq <;> omega)
  have dis : Disjoint I J := disjoint_left.mpr (by
    intro j hj inJ
    obtain ⟨y,hy,yj⟩ := mem_image.mp hj
    obtain ⟨i,hi,ij⟩ := mem_image.mp inJ
    obtain ⟨x,hx,xi⟩ := mem_image.mp hi
    have touch : step n true (idx x) (idx y) := by rw [xi,yj,←ij]; exact step_next (bounds hi)
    have eq : x=y := ((h.relation x y).mpr (.inr touch)).resolve_right (ind x hx y hy)
    have il := bounds hi
    have impossible : successor n i ≠ i := by unfold successor; split <;> omega
    exact impossible (ij.trans (yj.symm.trans ((congrArg idx eq).symm.trans xi))))
  have sub : I∪J ⊆ range n := by
    intro j hj
    apply mem_range.mpr
    rcases mem_union.mp hj with a|b
    · exact bounds a
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp b; exact next_lt (bounds hi)
  have count := card_le_card sub
  rw [card_union_of_disjoint dis,card_range,sizeJ,size] at count
  omega

private theorem bipartite_upper {n f idx} (h : CycleClasses G n f idx)
    (seven : 7≤n) (odd : n%2=1) : bipartiteNumber G≤n-1 := by
  apply Finset.sup_le
  intro P hp
  obtain ⟨c,hc⟩ := (mem_filter.mp hp).2
  let A := P.filter (fun x => c x=true)
  let B := P \ A
  have boundA := class_independent h seven A (by
    intro x hx y hy adj
    obtain ⟨xp,xc⟩ := mem_filter.mp hx; obtain ⟨yp,yc⟩ := mem_filter.mp hy
    exact hc x xp y yp adj (xc.trans yc.symm))
  have isFalse {x} (hx : x∈B) : c x=false := by
    have ⟨a,b⟩ := mem_sdiff.mp hx
    cases ex : c x with
    | false => rfl
    | true => exact (b (mem_filter.mpr ⟨a,ex⟩)).elim
  have boundB := class_independent h seven B (by
    intro x hx y hy adj
    exact hc x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 adj ((isFalse hx).trans (isFalse hy).symm))
  have cnt : B.card+A.card=P.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

private def footprint {n : ℕ} (idx : V → ℕ) (S : Finset V) :=
  S.biUnion (fun x => adjacentClasses n (idx x))

omit [Fintype V] in
private theorem footprint_grows {n f idx} (h : CycleClasses G n f idx) {S : Finset V} {u v : V}
    (hu : u∈S) (uv : G.Adj u v) :
    (footprint (n:=n) idx (insert v S)).card ≤ (footprint (n:=n) idx S).card+1 := by
  let A := footprint (n:=n) idx S
  let B := adjacentClasses n (idx v)
  have eq : footprint (n:=n) idx (insert v S)=A∪B := by simp [footprint,A,B,union_comm]
  rw [eq]
  change (A∪B).card ≤ A.card+1
  have old : adjacentClasses n (idx u) ⊆ A := fun _ hx => mem_biUnion.mpr ⟨u,hu,hx⟩
  rcases (h.relation u v).mp (.inr uv) with same|stepUV
  · have inc : B⊆A := by simpa only [B,←same] using old
    rw [union_eq_left.mpr inc]; omega
  by_cases same : idx u=idx v
  · have inc : B⊆A := by simpa only [B,←same] using old
    rw [union_eq_left.mpr inc]; omega
  have iu := h.bound u; have iv := h.bound v
  have vu : step n true (idx v) (idx u) := by unfold step at *; tauto
  have pair : ({idx u,idx v}:Finset ℕ) ⊆ A∩B := by
    intro j hj
    rcases mem_insert.mp hj with a|b
    · subst j; exact mem_inter.mpr ⟨old ((mem_adjacentClasses iu iu).mpr (.inl rfl)),
        (mem_adjacentClasses iv iu).mpr (.inr vu)⟩
    · obtain rfl := mem_singleton.mp b
      exact mem_inter.mpr ⟨old ((mem_adjacentClasses iu iv).mpr (.inr stepUV)),
        (mem_adjacentClasses iv iv).mpr (.inl rfl)⟩
  have overlap : 2≤(A∩B).card := by simpa [same] using card_le_card pair
  have bound : B.card≤3 := by
    have := card_insert_le (idx v) ({successor n (idx v),predecessor n (idx v)} : Finset ℕ)
    have := card_insert_le (successor n (idx v)) ({predecessor n (idx v)} : Finset ℕ)
    simp only [card_singleton] at *
    unfold B adjacentClasses; omega
  have count := card_union_add_card_inter A B
  change (A∪B).card ≤ A.card+1
  omega


omit [Fintype V] in
private theorem footprint_bound_from {n f idx} (h : CycleClasses G n f idx)
    {K : Finset V} (conn : linked G K) (S : Finset V) (sub : S⊆K) (non : S.Nonempty)
    (adv : (footprint (n:=n) idx S).card ≤ S.card+2) :
    (footprint (n:=n) idx K).card ≤ K.card+2 := by
  by_cases done : K⊆S
  · rwa [subset_antisymm sub done] at adv
  obtain ⟨w,hw,out⟩ := Finset.not_subset.mp done
  obtain ⟨r,hr⟩ := non
  obtain ⟨a,b,ha,hb,edge⟩ := crosses (G.induce (K : Set V)) conn
    (A:=fun z => z.val∈S) (u:=⟨r,sub hr⟩) (v:=⟨w,hw⟩) hr out
  have new := footprint_grows h ha (show G.Adj a.val b.val from edge)
  have sub' : insert b.val S⊆K := insert_subset b.property sub
  apply footprint_bound_from h conn (insert b.val S) sub' ⟨b.val,mem_insert_self _ _⟩
  rw [card_insert_of_notMem hb]
  omega
termination_by K.card-S.card
decreasing_by
  have enough := card_le_card sub'
  rw [card_insert_of_notMem hb] at *
  omega

omit [Fintype V] in
private theorem dominating_lower {n f idx} (h : CycleClasses G n f idx)
    {K : Finset V} (conn : linked G K) (dom : ∀ z, covered G K z) : n ≤ K.card+2 := by
  obtain ⟨⟨r,hr⟩⟩ := conn.nonempty
  have init : (footprint (n:=n) idx {r}).card ≤ ({r} : Finset V).card+2 := by
    have outer := card_insert_le (idx r) ({successor n (idx r),predecessor n (idx r)} : Finset ℕ)
    have inner := card_insert_le (successor n (idx r)) ({predecessor n (idx r)} : Finset ℕ)
    simp only [footprint, singleton_biUnion, adjacentClasses, card_singleton] at *
    omega
  have count := footprint_bound_from h conn {r} (singleton_subset_iff.mpr hr) ⟨r,mem_singleton_self _⟩ init
  have sub : range n ⊆ footprint (n:=n) idx K := by
    intro i hi
    have il := mem_range.mp hi
    have rep := h.sectionIndex i il
    rcases dom (f i) with inside|⟨z,hz,edge⟩
    · exact mem_biUnion.mpr ⟨f i,inside,(mem_adjacentClasses (h.bound _) il).mpr (.inl rep)⟩
    · have near' := (h.relation z (f i)).mp (.inr edge)
      rw [rep] at near'
      exact mem_biUnion.mpr ⟨z,hz,(mem_adjacentClasses (h.bound _) il).mpr near'⟩
  have cover := card_le_card sub
  rw [card_range] at cover
  omega

/-- Exact bipartite and connected domination numbers of an odd cycle of nonempty cliques. -/
theorem invariants_of_odd_cycle_classes (hg : G.Connected) {n f idx} (seven : 7≤n)
    (odd : n%2=1) (h : CycleClasses G n f idx) :
    bipartiteNumber G=n-1 ∧ connectedDominationNumber G=n-2 := by
  have h0 := h.sectionIndex 0 (by omega)
  have h1 := h.sectionIndex 1 (by omega)
  let : Nontrivial V := ⟨⟨f 0,f 1,fun e => by have := congrArg idx e; omega⟩⟩
  obtain ⟨P,K,col,conn,dom,adv⟩ := one_saving G hg
  let sizes := {k : ℕ | ∃ S : Finset V, linked G S ∧ (∀ z,covered G S z) ∧ S.card=k}
  have existsK : K.card∈sizes := ⟨K,conn,dom,rfl⟩
  have small : connectedDominationNumber G≤K.card := Nat.sInf_le existsK
  have large : P.card≤bipartiteNumber G := le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ P,col⟩)
  obtain ⟨S,sc,sd,sz⟩ := Nat.sInf_mem (show sizes.Nonempty from ⟨_,existsK⟩)
  have low := dominating_lower h sc sd
  change S.card=connectedDominationNumber G at sz
  have high := bipartite_upper h seven odd
  omega

end SquarePeriphery
