-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Blowup

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def radius (G : SimpleGraph V) := sInf (Set.range (ecc G))

theorem radius_le (G : SimpleGraph V) (v : V) : radius G ≤ ecc G v := Nat.sInf_le ⟨v,rfl⟩

/-- A five-cycle that every outsider contacts at least three times places its
position zero within distance two of the entire graph. -/
private theorem five_small (hg : G.Connected) {f : ℕ → V} (p : Layout G 5 true f)
    (maximal : Longest G (5-1)) (claw : NoClaw G) : ecc G (f 0) ≤ 2 := by
  apply Finset.sup_le
  intro z _
  have within (k : ℕ) (hk : k<5) : G.dist (f 0) (f k) ≤ 2 := by
    have casesK : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases casesK with rfl|rfl|rfl|rfl|rfl
    · simp
    · rw [dist_eq_one_iff_adj.mpr (p.consecutive (i:=0) (by decide))]; decide
    · have t : G.dist (f 0) (f 2) ≤ G.dist (f 0) (f 1)+G.dist (f 1) (f 2) := hg.dist_triangle
      rw [dist_eq_one_iff_adj.mpr (p.consecutive (i:=0) (by decide)),
        dist_eq_one_iff_adj.mpr (p.consecutive (i:=1) (by decide))] at t
      exact t
    · have t : G.dist (f 0) (f 3) ≤ G.dist (f 0) (f 4)+G.dist (f 4) (f 3) := hg.dist_triangle
      rw [dist_eq_one_iff_adj.mpr ((p.edge 0 (by decide) 4 (by decide)).mpr (by simp [step])),
        dist_eq_one_iff_adj.mpr (p.consecutive (i:=3) (by decide)).symm] at t
      exact t
    · rw [dist_eq_one_iff_adj.mpr ((p.edge 0 (by decide) 4 (by decide)).mpr (by simp [step]))]; decide
  by_cases hz : z ∈ positions f 5
  · obtain ⟨k,hk,rfl⟩ := mem_positions.mp hz
    exact within k hk
  obtain ⟨v,hv,vz⟩ := (p.dominates hg (by decide) maximal claw z).resolve_left hz
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp hv
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,ea,eb,ec⟩ :=
    p.threeContacts (by decide) maximal claw hz ⟨i,hi,vz.symm⟩
  have someNear : ∃ k, (k=0 ∨ k=1 ∨ k=4) ∧ G.Adj z (f k) := by
    by_contra! none
    have no (k : ℕ) (h : G.Adj z (f k)) : k≠0 ∧ k≠1 ∧ k≠4 :=
      ⟨fun e => none k (.inl e) h,fun e => none k (.inr (.inl e)) h,fun e => none k (.inr (.inr e)) h⟩
    have := no _ ea; have := no _ eb; have := no _ ec; omega
  obtain ⟨k,good,e⟩ := someNear
  have one : G.dist (f 0) (f k) ≤ 1 := by
    rcases good with rfl|rfl|rfl
    · simp
    · exact le_of_eq (dist_eq_one_iff_adj.mpr (p.consecutive (i:=0) (by decide)))
    · exact le_of_eq (dist_eq_one_iff_adj.mpr ((p.edge 0 (by decide) 4 (by decide)).mpr (by simp [step])))
  have t : G.dist (f 0) z ≤ G.dist (f 0) (f k)+G.dist (f k) z := hg.dist_triangle
  rw [dist_eq_one_iff_adj.mpr e.symm] at t
  omega

/-- At radius at least three equality yields a cyclic partition even when the
diameter is only three. -/
theorem radius_classes (hg : G.Connected) (radiusThree : ∀ x, 3≤ecc G x) (missing : ¬saving G 2) :
    ∃ n f idx, 7≤n ∧ n%2=1 ∧ Layout G n true f ∧ CycleClasses G n f idx := by
  let : Nonempty V := hg.nonempty
  obtain ⟨v⟩ := hg.nonempty
  have D := (radiusThree v).trans (ecc_le_diam G v)
  obtain ⟨m,g,path,lower,maximal⟩ := longest_path hg
  obtain ⟨x,hole⟩ := longest_closes hg path maximal (by omega) missing
  have max' : Longest G (m+1-1) := by simpa [Longest] using maximal
  have six : 6≤m+1 := by
    by_contra neg
    have eq : m=4 := by omega
    subst m
    have upper := five_small hg hole max' (noClaw_of_missing hg missing)
    have low := radiusThree (putLast g 4 x 0)
    omega
  have odd := hole.oddHole hg six max' missing
  have seven : 7≤m+1 := by omega
  obtain ⟨idx,C⟩ := cycle_classes hg radiusThree hole seven max' missing
  exact ⟨_,_,idx,seven,odd,hole,C⟩
#print axioms radius_classes
end SquarePeriphery
