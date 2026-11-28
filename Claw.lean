-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Domination

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
private theorem same_pair (M : Finset V) (h : M.card = 3) (f : V → Bool) :
    ∃ t ∈ M, ∃ c, ∀ z ∈ M, z ≠ t → f z = c := by
  obtain ⟨a,b,d,ab,ad,bd,rfl⟩ := card_eq_three.mp h
  by_cases h : f a = f b
  · exact ⟨d,by simp,f a,by simp_all⟩
  by_cases h' : f a = f d
  · exact ⟨b,by simp,f a,by simp_all⟩
  have eq : f b = f d := by cases ha : f a <;> cases hb : f b <;> cases hd : f d <;> simp_all
  exact ⟨a,by simp,f b,by simp_all⟩

/-- Grow a connected colored set with three marked leaves. Two leaves have a
common color. If their removal fails to dominate the full neighborhood, an
undominated neighbor has only that color among its contacts and can be added. -/
private theorem three_saving (hg : G.Connected) (K M : Finset V) (f : V → Bool)
    (three : M.card = 3) (apart : Disjoint K M) (conn : linked G K)
    (close : ∀ x ∈ M, covered G K x) (color : proper G (K ∪ M) f) : saving G 2 := by
  obtain ⟨t,ht,c,mono⟩ := same_pair M three f
  let P := K ∪ M
  let B := insert t K
  have unionCount : P.card = K.card+M.card := card_union_of_disjoint apart
  by_cases safe : ∀ y, covered G P y → covered G B y
  · have grow := card_insert_le t K
    exact extend_seed G hg (P := P) (K := B) ⟨t,mem_union_right _ ht⟩ color
      (linked_insert G conn (close t ht)) safe (by dsimp [B]; omega)
  push Not at safe
  obtain ⟨y,contact,uncovered⟩ := safe
  have oldCover (x : V) (hx : x ∈ P) : covered G K x := by
    exact (mem_union.mp hx).elim Or.inl (close x)
  have fresh : y ∉ P := fun h => uncovered (covered_insert G (oldCover y h))
  obtain ⟨a,ha,edge⟩ := contact.resolve_left fresh
  have leavesOnly (w : V) (hw : w ∈ P) (hwy : G.Adj w y) : w ∈ M ∧ w ≠ t := by
    have noK : w ∉ K := fun hk => uncovered (.inr ⟨w,mem_insert_of_mem hk,hwy⟩)
    exact ⟨(mem_union.mp hw).resolve_left noK,fun eq => uncovered (.inr ⟨w,mem_insert.mpr (.inl eq),hwy⟩)⟩
  obtain ⟨am,_⟩ := leavesOnly a ha edge
  have monoAll (w : V) (hw : w ∈ P) (hwy : G.Adj w y) : f w = c :=
    (leavesOnly w hw hwy).elim (mono w)
  let K' := insert a K
  let M' := insert y (M.erase a)
  have enlarged : K' ∪ M' = insert y P := by
    ext v; simp [K',M',P]; grind
  have newM : M'.card = 3 := by
    have erase := card_erase_add_one am
    have newY : y ∉ M.erase a := fun h => fresh (mem_union_right _ (mem_of_mem_erase h))
    dsimp [M']; rw [card_insert_of_notMem newY]; omega
  have separate : Disjoint K' M' := by
    apply Finset.disjoint_left.mpr
    intro w hw hm
    rcases mem_insert.mp hm with rfl | hm
    · rcases mem_insert.mp hw with rfl | yk
      · exact edge.ne rfl
      · exact fresh (mem_union_left _ yk)
    · rcases mem_insert.mp hw with rfl | wk
      · exact (mem_erase.mp hm).1 rfl
      · exact Finset.disjoint_left.mp apart wk (mem_of_mem_erase hm)
  refine three_saving hg K' M' (fun x => if x = y then !c else f x) newM separate
    (linked_insert G conn (close a am)) ?_ ?_
  · intro x h
    rcases mem_insert.mp h with rfl | h
    · exact .inr ⟨a,mem_insert_self _ _,edge⟩
    · exact covered_insert G (close x (mem_of_mem_erase h))
  · rw [enlarged]
    exact append_color G color fresh c monoAll
termination_by Fintype.card V - (K ∪ M).card
decreasing_by
  rw [enlarged,card_insert_of_notMem fresh]
  have h := card_le_univ (insert y P)
  rw [card_insert_of_notMem fresh] at h
  change Fintype.card V - (P.card + 1) < Fintype.card V - P.card
  omega

/-- Three independent neighbors of one vertex imply a two-vertex advantage. -/
theorem claw_saving (hg : G.Connected) {a : V} (M : Finset V) (hM : M.card = 3)
    (star : ∀ x ∈ M, G.Adj a x) (indep : ∀ x ∈ M, ∀ y ∈ M, ¬G.Adj x y) : saving G 2 := by
  let K : Finset V := {a}
  have notMem : a ∉ M := fun h => (star a h).ne rfl
  have sep : Disjoint K M := by simpa [K] using notMem
  apply three_saving G hg K M (fun x => decide (x = a)) hM sep (linked_singleton G a)
    (fun x hx => .inr ⟨a,mem_singleton_self _,star x hx⟩)
  intro x hx y hy adj
  rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with j | j
  · exact (adj.ne ((mem_singleton.mp h).trans (mem_singleton.mp j).symm)).elim
  · have eq := mem_singleton.mp h
    have diff : y ≠ a := fun e => notMem (e ▸ j)
    simp [eq,diff]
  · have eq := mem_singleton.mp j
    have diff : x ≠ a := fun e => notMem (e ▸ h)
    simp [eq,diff]
  · exact (indep x h y j adj).elim

#print axioms claw_saving
end SquarePeriphery
