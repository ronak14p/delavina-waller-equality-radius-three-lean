-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import CapPaths

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

def oneLabel (f : ℕ → V) (x : V) : Option ℕ → V
  | none => x
  | some i => f i

def oneEdge (n : ℕ) (H : ℕ → Prop) : Option ℕ → Option ℕ → Prop
  | none, none => False
  | some i, none => H i
  | none, some j => H j
  | some i, some j => step n true i j

theorem Layout.splice {n f} (p : Layout G n true f) {x : V} (out : x ∉ positions f n)
    (H : ℕ → Prop) (contacts : ∀ i<n, G.Adj x (f i) ↔ H i)
    (m : ℕ) (c : Bool) (g : ℕ → Option ℕ) (valid : ∀ i<m, ∀ j, g i=some j → j<n)
    (inj : ∀ i<m, ∀ j<m, g i=g j → i=j)
    (edges : ∀ i<m, ∀ j<m, oneEdge n H (g i) (g j) ↔ step m c i j) :
    Layout G m c (fun i => oneLabel f x (g i)) := by
  have fresh (i : ℕ) (hi : i<n) : x≠f i := fun e => out (mem_positions.mpr ⟨i,hi,e.symm⟩)
  constructor
  · intro i hi j hj e
    apply inj i hi j hj
    cases ei : g i <;> cases ej : g j <;> simp [ei,ej,oneLabel] at e ⊢
    · exact (fresh _ (valid j hj _ ej) e).elim
    · exact (fresh _ (valid i hi _ ei) e.symm).elim
    · exact p.inj _ (valid i hi _ ei) _ (valid j hj _ ej) e
  · intro i hi j hj
    rw [←edges i hi j hj]
    cases ei : g i <;> cases ej : g j <;> simp [oneLabel,oneEdge]
    · exact contacts _ (valid j hj _ ej)
    · rw [G.adj_comm]; exact contacts _ (valid i hi _ ei)
    · exact p.edge _ (valid i hi _ ei) _ (valid j hj _ ej)

private def shortLabels (i : ℕ) : Option ℕ :=
  if i=1 then none else some (if i=0 then 0 else i+1)

private theorem capEnds {m g} (q : Layout G m true g) (six : 6≤m) (claw : NoClaw G)
    (dom : ∀ z, covered G (positions g m) z)
    (lower : ∀ K, linked G K → (∀ z, covered G K z) → m-1≤K.card) :
    ∃ z, z ∉ positions g m ∧ ∀ i<m, G.Adj z (g i) ↔ i=0 ∨ i+1=m := by
  let K := positions (fun i => g (1+i)) (m-2)
  have inner := q.pathPart 1 (m-2) (by omega) (.inr (by omega))
  have conn : linked G K := inner.prefixLinked (by omega) le_rfl
  have size : K.card=m-2 := inner.count
  have miss : ¬∀ z, covered G K z := by intro h; have := lower K conn h; omega
  obtain ⟨z,no⟩ := not_forall.mp miss
  have inside (i : ℕ) (lo : 0 < i) (up : i+1<m) : g i ∈ K :=
    mem_positions.mpr ⟨i-1,by omega,congrArg g (by omega : 1+(i-1)=i)⟩
  have notTouch (i : ℕ) (lo : 0 < i) (up : i+1<m) : ¬G.Adj z (g i) :=
    fun e => no (.inr ⟨_,inside i lo up,e.symm⟩)
  have out : z ∉ positions g m := by
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_positions.mp h
    by_cases first : i=0
    · subst i
      exact no (.inr ⟨_,inside 1 (by omega) (by omega),(q.consecutive (i:=0) (by omega)).symm⟩)
    by_cases last : i=m-1
    · exact no (.inr ⟨_,inside (m-2) (by omega) (by omega),
        (by omega : m-2+1=i) ▸ q.consecutive (by omega)⟩)
    exact no (.inl (inside _ (by omega) (by omega)))
  obtain ⟨v,hv,vz⟩ := (dom z).resolve_left out
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp hv
  have where' : i=0 ∨ i=m-1 := by
    by_contra! h
    exact notTouch i (by omega) (by omega) vz.symm
  have both : G.Adj z (g 0) ∧ G.Adj z (g (m-1)) := by
    rcases where' with rfl|rfl
    · exact ⟨vz.symm,(q.hasTwoNeighbors (by omega) claw out vz.symm).resolve_left (notTouch 1 (by omega) (by omega))⟩
    · let k := m-1
      have hk : k<m := by dsimp [k]; omega
      have hk0 : shiftIndex m k 0=m-1 := by simp [shiftIndex,k,show m-1<m by omega]
      have hk1 : shiftIndex m k 1=0 := by unfold shiftIndex k; split <;> omega
      have hkL : shiftIndex m k (m-1)=m-2 := by unfold shiftIndex k; split <;> omega
      have out' : z ∉ positions (fun j => g (shiftIndex m k j)) m := by rwa [positions_turn hk]
      have either := (q.turn hk).hasTwoNeighbors (by omega) claw out' (by simpa only [hk0] using vz.symm)
      simp only [hk1,hkL] at either
      exact ⟨either.resolve_right (notTouch _ (by omega) (by omega)),vz.symm⟩
  refine ⟨z,out,fun i hi => ⟨fun e => ?_,?_⟩⟩
  · by_contra! h
    exact notTouch i (by omega) (by omega) e
  · rintro (rfl|eq)
    · exact both.1
    · simpa only [(by omega : i=m-1)] using both.2

theorem caps_exist {m g} (q : Layout G m true g) (six : 6≤m) (claw : NoClaw G)
    (dom : ∀ z, covered G (positions g m) z)
    (lower : ∀ K, linked G K → (∀ z, covered G K z) → m-1≤K.card) : ∃ a, Caps G m g a := by
  have each (i : ℕ) (hi : i<m) :
      ∃ z, z ∉ positions g m ∧ ∀ j<m, G.Adj z (g j) ↔ incident m i j := by
    let k := if i+1=m then 0 else i+1
    have hk : k<m := by dsimp [k]; split <;> omega
    have eq := positions_turn hk g
    obtain ⟨z,out,contacts⟩ := capEnds (q.turn hk) six claw (fun z => eq ▸ dom z) lower
    refine ⟨z,eq ▸ out,fun j hj => ?_⟩
    obtain ⟨u,hu,eu⟩ := shiftIndex_onto hk hj
    have h := contacts u hu
    rw [eu] at h
    rw [h,← eu]
    unfold incident shiftIndex k
    split_ifs <;> omega
  let a := fun i => if hi : i<m then (each i hi).choose else g 0
  exact ⟨a,fun i hi => by simpa [a,hi] using (each i hi).choose_spec.1,
    fun i hi j hj => by simpa [a,hi] using (each i hi).choose_spec.2 j hj⟩

theorem no_four_contacts [Fintype V] (hg : G.Connected) (radiusThree : ∀ v, 3≤ecc G v)
    {n f} (p : Layout G n true f) (seven : 7≤n) (maximal : Longest G (n-1))
    (missing : ¬saving G 2) {x : V} (out : x ∉ positions f n)
    (contacts : ∀ j<n, G.Adj x (f j) ↔ j<4) : False := by
  let m := n-1
  let g := fun i => oneLabel f x (shortLabels i)
  have q : Layout G m true g := p.splice out (· < 4) contacts m true shortLabels
    (by intro i hi j e; unfold shortLabels at e; dsimp [m] at hi; split_ifs at e <;> simp_all <;> omega)
    (by intro i hi j hj e; unfold shortLabels at e; dsimp [m] at hi hj; split_ifs at e <;> simp_all)
    (by intro i hi j hj; unfold shortLabels m at *; split_ifs <;> simp [oneEdge,step] <;> omega)
  have claw := noClaw_of_missing hg missing
  have kept (j : ℕ) (hj : j<n) (one : j≠1) (two : j≠2) : f j ∈ positions g m := by
    refine mem_positions.mpr ⟨if j=0 then 0 else j-1,?_,?_⟩
    · dsimp [m]; split <;> omega
    · dsimp [g,shortLabels]; split_ifs <;> simp_all [oneLabel] <;> congr 1 <;> omega
  have member : x ∈ positions g m := mem_positions.mpr ⟨1,by dsimp [m]; omega,by simp [g,shortLabels,oneLabel]⟩
  have dom (z : V) : covered G (positions g m) z := by
    by_cases hz : z ∈ positions f n
    · obtain ⟨j,hj,rfl⟩ := mem_positions.mp hz
      by_cases e : j=1 ∨ j=2
      · exact .inr ⟨x,member,(contacts _ hj).mpr (by omega)⟩
      · exact .inl (kept j hj (by tauto) (by tauto))
    obtain ⟨u,hu,uz⟩ := (p.dominates hg (by omega) maximal claw z).resolve_left hz
    obtain ⟨i,hi,rfl⟩ := mem_positions.mp hu
    obtain ⟨v,hv,w,hw,diff,non,zv,zw⟩ := p.twoNonadjacent (by omega) maximal claw hz ⟨i,hi,uz.symm⟩
    obtain ⟨j,hj,rfl⟩ := mem_positions.mp hv
    obtain ⟨k,hk,rfl⟩ := mem_positions.mp hw
    by_cases first : j≠1 ∧ j≠2
    · exact .inr ⟨_,kept _ hj first.1 first.2,zv.symm⟩
    have second : k≠1 ∧ k≠2 := by
      by_contra! neg
      have ne : j≠k := fun e => diff (congrArg f e)
      exact non ((p.edge _ hj _ hk).mpr (by unfold step; omega))
    exact .inr ⟨_,kept _ hk second.1 second.2,zw.symm⟩
  have six : 6≤m := by dsimp [m]; omega
  obtain ⟨a,cap⟩ := caps_exist q six claw dom (fun K conn hd => by
    have lower := p.coreLower (by omega) missing conn hd
    dsimp [m]; omega)
  have cc := cap.clique six claw (cap.sides q six maximal) (cap.remote q six maximal)
  have clique : ∀ u ∈ positions a m, ∀ v ∈ positions a m, u≠v → G.Adj u v := by
    intro u hu v hv ne
    obtain ⟨i,hi,rfl⟩ := mem_positions.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_positions.mp hv
    exact cc i hi j hj (fun eq => ne (congrArg a eq))
  have upper := ecc_of_clique_core hg clique (cap.dominates q six claw dom)
    (mem_positions.mpr ⟨0,by omega,rfl⟩ : a 0 ∈ positions a m)
  have lb := radiusThree (a 0)
  omega

#print axioms no_four_contacts
end SquarePeriphery
