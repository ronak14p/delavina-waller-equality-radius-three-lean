-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Holes

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Removing the first and last vertices of an extremal cycle leaves a
connected dominating path. Rotation permits any consecutive pair. -/
theorem Layout.trimmedCore (hg : G.Connected) {n f} (p : Layout G n true f)
    (six : 6≤n) (maximal : Longest G (n-1)) (claw : NoClaw G) :
    let K := positions (fun i => f (1+i)) (n-2)
    linked G K ∧ (∀ z, covered G K z) ∧ K.card=n-2 := by
  let K := positions (fun i => f (1+i)) (n-2)
  have q := p.pathPart 1 (n-2) (by omega) (.inr (by omega))
  have inside (i : ℕ) (lo : 0 < i) (up : i+1<n) : f i ∈ K :=
    mem_positions.mpr ⟨i-1,by omega,congrArg f (by omega : 1+(i-1)=i)⟩
  refine ⟨q.prefixLinked (by omega) le_rfl,?_,q.count⟩
  intro z
  by_cases hz : z ∈ positions f n
  · obtain ⟨i,hi,rfl⟩ := mem_positions.mp hz
    by_cases left : i=0
    · subst i
      exact .inr ⟨_,inside 1 (by omega) (by omega),(p.consecutive (i:=0) (by omega)).symm⟩
    by_cases right : i=n-1
    · exact .inr ⟨_,inside (n-2) (by omega) (by omega),
        (by omega : n-2+1=i) ▸ p.consecutive (by omega)⟩
    exact .inl (inside _ (by omega) (by omega))
  obtain ⟨y,hy,edge⟩ := (p.dominates hg (by omega) maximal claw z).resolve_left hz
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp hy
  obtain ⟨j,_,lo,up,e⟩ := p.meetsMiddle (by omega) maximal hz ⟨_,hi,edge⟩
  exact .inr ⟨_,inside j lo up,e⟩

theorem Layout.oddHole (hg : G.Connected) {n f} (p : Layout G n true f)
    (six : 6≤n) (maximal : Longest G (n-1)) (missing : ¬saving G 2) : n%2=1 := by
  by_contra no
  obtain ⟨col,proper⟩ := p.bipartite (.inr (by omega))
  obtain ⟨conn,dom,count⟩ := p.trimmedCore hg six maximal (noClaw_of_missing hg missing)
  exact missing ⟨_,_,⟨col,proper⟩,conn,dom,by rw [count,p.count]; omega⟩

omit [Fintype V] in
theorem Layout.coreLower {n f} (p : Layout G n true f) (six : 6≤n)
    (missing : ¬saving G 2) {K : Finset V} (conn : linked G K)
    (dom : ∀ z, covered G K z) : n-2 ≤ K.card := by
  have path := p.pathPart 0 (n-1) (by omega) (.inr (by omega))
  obtain ⟨col,proper⟩ := path.bipartite (.inl rfl)
  by_contra no
  exact missing ⟨_,_,⟨col,proper⟩,conn,dom,by rw [path.count]; omega⟩

end SquarePeriphery
