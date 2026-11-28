-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Triple

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

def contactIndices (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (z : V) :=
  (range n).filter fun i => G.Adj z (f i)

theorem TripleContact.count {n f z} (h : TripleContact G n f z) (seven : 7≤n) :
    (contactIndices G n f z).card=3 := by
  obtain ⟨k,hk,hits⟩ := h
  let u := predecessor n k
  let v := successor n k
  have eq : contactIndices G n f z={k,u,v} := by
    ext i
    simp only [contactIndices,mem_filter,mem_range,mem_insert,mem_singleton]
    by_cases hi : i<n
    · rw [hits i hi]
      unfold u v predecessor successor
      simp [step,hi]; split_ifs <;> omega
    · unfold u v predecessor successor
      split_ifs <;> omega
  have distinct : k≠u ∧ k≠v ∧ u≠v := by
    unfold u v predecessor successor; split_ifs <;> omega
  rw [eq]
  simp [distinct.1,distinct.2.1,distinct.2.2]

def near (G : SimpleGraph V) (x y : V) := x=y ∨ G.Adj x y

theorem near_comm (x y : V) : near G x y ↔ near G y x :=
  or_congr eq_comm (G.adj_comm x y)

private theorem replaced {n f} (p : Layout G n true f) {x : V} (out : x ∉ positions f n)
    {k : ℕ} (hk : k<n) (hit : ∀ i<n, G.Adj x (f i) ↔ i=k ∨ step n true i k) :
    Layout G n true (fun i => if i=k then x else f i) := by
  have diff (i : ℕ) (hi : i<n) : f i ≠ x := fun e => out (mem_positions.mpr ⟨i,hi,e⟩)
  constructor
  · intro i hi j hj e
    split_ifs at e with u v v
    · omega
    · exact (diff j hj e.symm).elim
    · exact (diff i hi e).elim
    · exact p.inj _ hi _ hj e
  · intro i hi j hj
    by_cases ei : i=k <;> by_cases ej : j=k
    · subst i; subst j
      simpa using (p.edge k hk k hk)
    · subst i; simp only [ite_true,ej,ite_false]
      rw [hit _ hj]
      simp [ej,step]; tauto
    · subst j; simp only [ite_true,ei,ite_false]
      rw [G.adj_comm,hit _ hi]; simp [ei]
    · simp only [ei,ej,ite_false]; exact p.edge _ hi _ hj

structure CycleClasses (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (index : V → ℕ) : Prop where
  bound : ∀ x, index x<n
  sectionIndex : ∀ i<n, index (f i)=i
  relation : ∀ x y, near G x y ↔ index x=index y ∨ step n true (index x) (index y)

theorem cycle_classes [Fintype V] (hg : G.Connected) (radiusThree : ∀ v, 3≤ecc G v) {n f}
    (p : Layout G n true f) (seven : 7≤n) (maximal : Longest G (n-1))
    (missing : ¬saving G 2) : ∃ index, CycleClasses G n f index := by
  have assign (x : V) : ∃ k<n, (x ∈ positions f n → x=f k) ∧
      ∀ z, near G z x ↔ near G z (f k) := by
    by_cases base : x ∈ positions f n
    · obtain ⟨k,hk,rfl⟩ := mem_positions.mp base
      exact ⟨k,hk,fun _ => rfl,fun _ => Iff.rfl⟩
    obtain ⟨k,hk,hit⟩ := all_triples hg radiusThree p seven maximal missing base
    let g := fun i => if i=k then x else f i
    have q : Layout G n true g := replaced p base hk hit
    have xk := (hit k hk).mpr (.inl rfl)
    refine ⟨k,hk,fun bad => (base bad).elim,fun z => ?_⟩
    by_cases zx : z=x
    · subst z
      exact ⟨fun _ => .inr xk,fun _ => .inl rfl⟩
    by_cases zj : z ∈ positions f n
    · obtain ⟨j,hj,rfl⟩ := mem_positions.mp zj
      unfold near
      rw [G.adj_comm (v:=x),hit _ hj,p.edge _ hj _ hk]
      constructor
      · rintro (bad|e|e)
        · exact (zx bad).elim
        · exact .inl (congrArg f e)
        · exact .inr e
      · rintro (e|e)
        · exact .inr (.inl (p.inj _ hj _ hk e))
        · exact .inr (.inr e)
    have zk : z≠f k := fun e => zj (mem_positions.mpr ⟨k,hk,e.symm⟩)
    have outg : z ∉ positions g n := by
      intro h
      obtain ⟨i,hi,e⟩ := mem_positions.mp h
      dsimp [g] at e; split at e
      · exact zx e.symm
      · exact zj (mem_positions.mpr ⟨_,hi,e⟩)
    let A := contactIndices G n f z
    let B := contactIndices G n g z
    have counts : A.card=B.card :=
      ((all_triples hg radiusThree p seven maximal missing zj).count seven).trans
        ((all_triples hg radiusThree q seven maximal missing outg).count seven).symm
    have same : A.erase k = B.erase k := by
      ext i
      by_cases eq : i=k
      · simp [eq]
      · simp [A,B,contactIndices,g,eq]
    have eqMem : k ∈ A ↔ k ∈ B := by
      by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [ha,hb]
      · have cnt := card_erase_add_one ha
        rw [same,erase_eq_of_notMem hb] at cnt; omega
      · have cnt := card_erase_add_one hb
        rw [←same,erase_eq_of_notMem ha] at cnt; omega
    simpa [A,B,contactIndices,g,near,hk,zx,zk] using eqMem.symm
  let index := fun x => (assign x).choose
  have rep (x : V) := (assign x).choose_spec
  have hb (x : V) : index x<n := (rep x).1
  have hs (i : ℕ) (hi : i<n) : index (f i)=i :=
    p.inj _ (hb _) _ hi ((rep (f i)).2.1 (mem_positions.mpr ⟨i,hi,rfl⟩)).symm
  refine ⟨index,hb,hs,fun x y => ?_⟩
  calc
    near G x y ↔ near G x (f (index y)) := (rep y).2.2 x
    _ ↔ near G (f (index y)) x := near_comm _ _
    _ ↔ near G (f (index y)) (f (index x)) := (rep x).2.2 _
    _ ↔ near G (f (index x)) (f (index y)) := near_comm _ _
    _ ↔ _ := by
      unfold near
      rw [p.edge _ (hb _) _ (hb _)]
      exact or_congr ⟨p.inj _ (hb _) _ (hb _),congrArg f⟩ Iff.rfl

#print axioms cycle_classes
end SquarePeriphery
