-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Caps

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

private def label (f a : ℕ → V) : ℕ ⊕ ℕ → V := Sum.elim f a
private def index : ℕ ⊕ ℕ → ℕ := Sum.elim id id

private def labelEdge (n : ℕ) (A : ℕ → ℕ → Prop) : ℕ ⊕ ℕ → ℕ ⊕ ℕ → Prop
  | .inl i, .inl j => step n true i j
  | .inl i, .inr j => incident n j i
  | .inr i, .inl j => incident n i j
  | .inr i, .inr j => A i j

private theorem capPath {n m f a} (p : Layout G n true f) (caps : Caps G n f a)
    (six : 6≤n) (A : ℕ → ℕ → Prop) (rel : ∀ i<n, ∀ j<n, G.Adj (a i) (a j) ↔ A i j)
    (g : ℕ → ℕ ⊕ ℕ) (valid : ∀ i<m, index (g i)<n)
    (inj : ∀ i<m, ∀ j<m, g i=g j → i=j)
    (edge : ∀ i<m, ∀ j<m, labelEdge n A (g i) (g j) ↔ step m false i j) :
    Layout G m false (fun i => label f a (g i)) := by
  have apart (i j : ℕ) (hi : i<n) (hj : j<n) : a i ≠ f j :=
    fun e => caps.outside i hi (mem_positions.mpr ⟨j,hj,e.symm⟩)
  constructor
  · intro i hi j hj e
    have gi := valid i hi
    have gj := valid j hj
    apply inj i hi j hj
    cases ei : g i with
    | inl u =>
      cases ej : g j with
      | inl v =>
        simp [ei,ej,index,label] at gi gj e
        exact congrArg Sum.inl (p.inj u gi v gj e)
      | inr v =>
        simp [ei,ej,index,label] at gi gj e
        exact (apart v u gj gi e.symm).elim
    | inr u =>
      cases ej : g j with
      | inl v =>
        simp [ei,ej,index,label] at gi gj e
        exact (apart u v gi gj e).elim
      | inr v =>
        simp [ei,ej,index,label] at gi gj e
        exact congrArg Sum.inr (caps.injective six gi gj e)
  · intro i hi j hj
    rw [← edge i hi j hj]
    have gi := valid i hi
    have gj := valid j hj
    cases ei : g i <;> cases ej : g j <;> simp [ei,ej,index,label,labelEdge] at gi gj ⊢
    · exact p.edge _ gi _ gj
    · rw [G.adj_comm]; exact caps.contact _ gj _ gi
    · exact caps.contact _ gi _ gj
    · exact rel _ gi _ gj

theorem Caps.turn {n f a} (h : Caps G n f a) {k} (hk : k<n) :
    Caps G n (fun i => f (shiftIndex n k i)) (fun i => a (shiftIndex n k i)) := by
  constructor
  · intro i hi
    rw [positions_turn hk]
    exact h.outside _ (shiftIndex_lt hk hi)
  · intro i hi j hj
    rw [h.contact _ (shiftIndex_lt hk hi) _ (shiftIndex_lt hk hj)]
    unfold incident shiftIndex
    split_ifs <;> omega

private def openLabels (n i : ℕ) : ℕ ⊕ ℕ :=
  if i=0 then .inr 0 else if i=n then .inr 1 else .inl (if i=1 then 0 else n+1-i)

/-- The two caps at a common cycle vertex must be adjacent, since otherwise
deleting the common vertex and adding both caps strictly extends a longest path. -/
theorem Caps.firstEdge {n f a} (h : Caps G n f a) (p : Layout G n true f) (six : 6≤n)
    (maximal : Longest G n) : G.Adj (a 0) (a 1) := by
  by_contra miss
  have back : ¬G.Adj (a 1) (a 0) := fun e => miss e.symm
  have made := capPath (m:=n+1) p h six (fun i j => G.Adj (a i) (a j)) (fun _ _ _ _ => Iff.rfl)
    (openLabels n) (by
      intro i hi; unfold openLabels; split_ifs <;> simp [index] <;> omega)
    (by
      intro i hi j hj eq
      unfold openLabels at eq; split_ifs at eq <;> simp_all <;> omega)
    (by
      intro i hi j hj
      unfold openLabels
      split_ifs <;> simp [labelEdge,step,incident,miss,back] <;> omega)
  have := maximal _ _ made
  omega

theorem Caps.sides {n f a} (h : Caps G n f a) (p : Layout G n true f) (six : 6≤n)
    (maximal : Longest G n) : ∀ i<n, ∀ j<n, step n true i j → G.Adj (a i) (a j) := by
  have next (i : ℕ) (hi : i<n) : G.Adj (a i) (a (if i+1=n then 0 else i+1)) := by
    have e := (h.turn hi).firstEdge (p.turn hi) six maximal
    have e0 : shiftIndex n i 0=i := by simp [shiftIndex,hi]
    have e1 : shiftIndex n i 1=(if i+1=n then 0 else i+1) := by
      unfold shiftIndex; split_ifs <;> omega
    simpa only [e0,e1] using e
  intro i hi j hj s
  have either : j=(if i+1=n then 0 else i+1) ∨ i=(if j+1=n then 0 else j+1) := by
    simp [step] at s
    split_ifs <;> omega
  rcases either with e|e
  · rw [e]; exact next i hi
  · rw [e]; exact (next j hj).symm

private def doubleLabels (i : ℕ) : ℕ ⊕ ℕ :=
  if i=0 then .inr 0 else if i=3 then .inr 2 else if i=4 then .inr 3
  else .inl (if i≤2 then i else i-1)

/-- In the absence of a nonconsecutive cap edge the indicated three caps and
all but two cycle vertices induce a path with n+1 vertices. -/
theorem Caps.remote {n f a} (h : Caps G n f a) (p : Layout G n true f) (six : 6≤n)
    (maximal : Longest G n) :
    ∃ i<n, ∃ j<n, i≠j ∧ ¬step n true i j ∧ G.Adj (a i) (a j) := by
  by_contra! no
  have rel (i : ℕ) (hi : i<n) (j : ℕ) (hj : j<n) :
      G.Adj (a i) (a j) ↔ step n true i j := by
    refine ⟨fun e => ?_,h.sides p six maximal i hi j hj⟩
    by_contra miss
    exact no i hi j hj (fun eq => e.ne (congrArg a eq)) miss e
  have made := capPath (m:=n+1) p h six (step n true) rel doubleLabels (by
      intro i hi; unfold doubleLabels; split_ifs <;> simp [index] <;> omega)
    (by
      intro i hi j hj eq
      unfold doubleLabels at eq; split_ifs at eq <;> simp_all <;> omega)
    (by
      intro i hi j hj
      unfold doubleLabels
      split_ifs <;> simp [labelEdge,step,incident] <;> omega)
  have := maximal _ _ made
  omega

#print axioms Caps.remote
end SquarePeriphery
