-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import CoreBounds

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

/-- Incidence of vertex j with the cyclic edge starting at i. -/
def incident (n i j : ℕ) : Prop := j=i ∨ j=i+1 ∨ i+1=n ∧ j=0

structure Caps (G : SimpleGraph V) (n : ℕ) (f a : ℕ → V) : Prop where
  outside : ∀ i<n, a i ∉ positions f n
  contact : ∀ i<n, ∀ j<n, G.Adj (a i) (f j) ↔ incident n i j

private theorem end_distinguishes {n i j k : ℕ} (six : 6≤n) (_hi : i<n) (hj : j<n)
    (hk : k<n) (ij : i≠j) (disj : ¬step n true i j) (next : step n true j k) :
    ∃ t<n, incident n j t ∧ ¬incident n i t ∧ ¬incident n k t := by
  simp [step] at disj next
  by_cases first : incident n k j
  · refine ⟨if j+1=n then 0 else j+1,?_,?_,?_,?_⟩ <;>
      unfold incident at * <;> split_ifs <;> simp_all <;> omega
  · exact ⟨j,hj,.inl rfl,by unfold incident; omega,first⟩

theorem Caps.injective {n f a} (h : Caps G n f a) (six : 6≤n) {i j : ℕ}
    (hi : i<n) (hj : j<n) (eq : a i=a j) : i=j := by
  have same (k : ℕ) (hk : k<n) : incident n i k ↔ incident n j k := by
    rw [← h.contact i hi k hk,← h.contact j hj k hk,eq]
  have x := (same i hi).mp (.inl rfl)
  have y := (same j hj).mpr (.inl rfl)
  unfold incident at x y
  omega

theorem Caps.chordPropagates {n f a} (h : Caps G n f a) (six : 6≤n)
    (claw : NoClaw G) (sides : ∀ i<n, ∀ j<n, step n true i j → G.Adj (a i) (a j))
    {i j k : ℕ} (hi : i<n) (hj : j<n) (hk : k<n) (ij : i≠j) (ik : i≠k)
    (disj : ¬step n true i j) (next : step n true j k) (chord : G.Adj (a i) (a j)) :
    G.Adj (a i) (a k) := by
  obtain ⟨t,ht,tj,ti,tk⟩ := end_distinguishes six hi hj hk ij disj next
  have exterior (s : ℕ) (hs : s<n) : a s ≠ f t :=
    fun e => h.outside s hs (mem_positions.mpr ⟨t,ht,e.symm⟩)
  rcases claw (a j) (a i) (a k) (f t) (fun e => ik (h.injective six hi hk e))
    (exterior i hi) (exterior k hk) chord.symm (sides j hj k hk next) ((h.contact j hj t ht).mpr tj)
    with yes|bad|bad
  · exact yes
  · exact (ti ((h.contact i hi t ht).mp bad)).elim
  · exact (tk ((h.contact k hk t ht).mp bad)).elim

theorem shiftIndex_step {n k i j : ℕ} (hk : k<n) (hi : i<n) (hj : j<n) :
    step n true (shiftIndex n k i) (shiftIndex n k j) ↔ step n true i j := by
  simp [step,shiftIndex]; split_ifs <;> omega

theorem shiftIndex_eq {n k i j : ℕ} (_hk : k<n) (hi : i<n) (hj : j<n) :
    shiftIndex n k i = shiftIndex n k j ↔ i=j := by
  unfold shiftIndex; split_ifs <;> omega

theorem shiftIndex_onto {n k : ℕ} (hk : k<n) {t : ℕ} (ht : t<n) :
    ∃ i<n, shiftIndex n k i=t := by
  refine ⟨if k ≤ t then t-k else n-k+t,?_,?_⟩
  · split <;> omega
  · unfold shiftIndex; split_ifs <;> omega

private theorem flood {P : ℕ → Prop} {n : ℕ} (six : 6≤n)
    (seed : ∃ j, 2≤j ∧ j+2≤n ∧ P j)
    (grow : ∀ j, 2≤j → j+2≤n → P j → P (j-1) ∧ P (j+1)) :
    ∀ k, 1≤k → k<n → P k := by
  classical
  let j := Nat.find seed
  obtain ⟨lo,hi,start⟩ := Nat.find_spec seed
  change 2≤j at lo
  change j+2≤n at hi
  change P j at start
  have two : j=2 := by
    by_contra neg
    have smaller := Nat.find_min seed (m:=j-1) (by change j-1<j; omega)
    exact smaller ⟨by omega,by omega,(grow j lo hi start).1⟩
  have start' : P 2 := two ▸ start
  have forward (k : ℕ) (lo : 2≤k) (hi : k<n) : P k := by
    induction k,lo using Nat.le_induction with
    | base => exact start'
    | succ k lk ih => exact (grow k lk (by omega) (ih (by omega))).2
  intro k lk hk
  by_cases small : k=1
  · subst k; exact (grow 2 (by omega) (by omega) start').1
  · exact forward k (by omega) hk

private theorem chord_universal {n : ℕ} (six : 6≤n) {A : ℕ → ℕ → Prop}
    (grow : ∀ i<n, ∀ j<n, ∀ k<n, i≠j → i≠k → ¬step n true i j →
      step n true j k → A i j → A i k) {i j : ℕ} (hi : i<n) (hj : j<n)
    (ne : i≠j) (far : ¬step n true i j) (edge : A i j) :
    ∀ k<n, k≠i → A i k := by
  let s := shiftIndex n i
  have zero : s 0=i := by simp [s,shiftIndex,hi]
  have ss {u v : ℕ} (hu : u<n) (hv : v<n) : step n true (s u) (s v) ↔ step n true u v :=
    shiftIndex_step hi hu hv
  have eqs {u v : ℕ} (hu : u<n) (hv : v<n) : s u=s v ↔ u=v := shiftIndex_eq hi hu hv
  have small (t : ℕ) (ht : t<n) : s t<n := shiftIndex_lt hi ht
  obtain ⟨u,hu,eu⟩ := shiftIndex_onto hi hj
  change s u=j at eu
  have far' : ¬step n true 0 u := fun h => far (by simpa only [zero,eu] using (ss (by omega) hu).mpr h)
  have u0 : u≠0 := fun h => ne (by rw [← eu,h,zero])
  have seed : ∃ u, 2≤u ∧ u+2≤n ∧ A i (s u) := by
    simp [step] at far'
    exact ⟨u,by omega,by omega,eu ▸ edge⟩
  have around (t : ℕ) (low : 2≤t) (up : t+2≤n) (adj : A i (s t)) {v : ℕ}
      (hv : v<n) (pos : 0 < v) (next : step n true t v) : A i (s v) := by
    have tlt : t<n := by omega
    have diff (u : ℕ) (hu : u<n) (pos : 0 < u) : i ≠ s u := by
      rw [←zero]
      exact fun e => (by omega : 0≠u) ((eqs (by omega) hu).mp e)
    apply grow i hi (s t) (small t tlt) (s v) (small v hv) (diff t tlt (by omega)) (diff v hv pos)
    · rw [←zero]
      intro e
      have q := (ss (by omega) tlt).mp e
      simp [step] at q; omega
    · exact (ss tlt hv).mpr next
    · exact adj
  have full := flood six seed (fun t lo up adj =>
    ⟨around t lo up adj (by omega) (by omega) (by unfold step; omega),
     around t lo up adj (by omega) (by omega) (.inl rfl)⟩)
  intro k hk diff
  obtain ⟨v,hv,ev⟩ := shiftIndex_onto hi hk
  change s v=k at ev
  have vp : v≠0 := fun e => diff (by rw [←ev,e,zero])
  exact ev ▸ full v (by omega) hv

theorem Caps.clique {n f a} (h : Caps G n f a) (six : 6≤n) (claw : NoClaw G)
    (sides : ∀ i<n, ∀ j<n, step n true i j → G.Adj (a i) (a j))
    (remote : ∃ i<n, ∃ j<n, i≠j ∧ ¬step n true i j ∧ G.Adj (a i) (a j)) :
    ∀ i<n, ∀ j<n, i≠j → G.Adj (a i) (a j) := by
  obtain ⟨u,hu,v,hv,uv,far,e⟩ := remote
  let A := fun i j => G.Adj (a i) (a j)
  have prop := @chord_universal n six A (fun i hi j hj k hk => h.chordPropagates six claw sides hi hj hk)
  have allU := prop hu hv uv far e
  let w := shiftIndex n u 3
  have hw : w<n := shiftIndex_lt hu (by omega)
  have separated : u≠w ∧ ¬step n true u w := by
    dsimp [w,shiftIndex]; simp [step]; split_ifs <;> omega
  have allW := prop hw hu separated.1.symm
    (fun h => separated.2 (by unfold step at *; tauto))
    (allU w hw separated.1.symm).symm
  intro i hi j hj ne
  by_cases iu : i=u
  · subst i; exact allU j hj ne.symm
  by_cases iw : i=w
  · subst i; exact allW j hj ne.symm
  by_cases near : step n true i u
  · have farW : ¬step n true i w := by
      simp [step] at near
      dsimp [w,shiftIndex]; simp [step]; split_ifs <;> omega
    exact prop hi hw iw farW (allW i hi iw).symm j hj ne.symm
  · exact prop hi hu iu near (allU i hi iu).symm j hj ne.symm

/-- A complete collection of caps dominates any claw-free graph dominated by
its underlying hole. Adjacency to a single cycle vertex would otherwise force
adjacency all the way around the hole. -/
theorem Caps.dominates {n f a} (h : Caps G n f a) (p : Layout G n true f) (six : 6≤n)
    (claw : NoClaw G) (dom : ∀ z, covered G (positions f n) z) :
    ∀ z, covered G (positions a n) z := by
  intro z
  by_contra miss
  have amem (i : ℕ) (hi : i<n) : a i ∈ positions a n := mem_positions.mpr ⟨i,hi,rfl⟩
  have noA (i : ℕ) (hi : i<n) : ¬G.Adj z (a i) := fun e => miss (.inr ⟨_,amem i hi,e.symm⟩)
  have notC : z ∉ positions f n := by
    intro hz
    obtain ⟨i,hi,rfl⟩ := mem_positions.mp hz
    exact noA i hi ((h.contact i hi i hi).mpr (.inl rfl)).symm
  obtain ⟨v,hv,e⟩ := (dom z).resolve_left notC
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp hv
  have prop (i j k : ℕ) (hi : i<n) (hj : j<n) (hk : k<n) (ei : G.Adj z (f i))
      (ij : step n true i j) (ki : incident n k i) (kj : ¬incident n k j) : G.Adj z (f j) := by
    have za : z≠a k := fun eq => miss (.inl (eq ▸ amem k hk))
    have zf : z≠f j := fun eq => notC (mem_positions.mpr ⟨j,hj,eq.symm⟩)
    have af : a k≠f j := fun eq => h.outside k hk (mem_positions.mpr ⟨j,hj,eq.symm⟩)
    rcases claw (f i) z (a k) (f j) za zf af ei.symm ((h.contact k hk i hi).mpr ki).symm
      ((p.edge i hi j hj).mpr ij) with bad|yes|bad
    · exact (noA k hk bad).elim
    · exact yes
    · exact (kj ((h.contact k hk j hj).mp bad)).elim
  have descend (t : ℕ) (ht : t<n) (edge : G.Adj z (f t)) : G.Adj z (f 0) := by
    induction t with
    | zero => exact edge
    | succ t ih => exact ih (by omega) (prop (t+1) t (t+1) ht (by omega) ht edge (.inr (.inl rfl))
        (.inl rfl) (by unfold incident; omega))
  have all (t : ℕ) (ht : t<n) : G.Adj z (f t) := by
    induction t with
    | zero => exact descend i hi e.symm
    | succ t ih =>
      let k := if t=0 then n-1 else t-1
      exact prop t (t+1) k (by omega) ht (by dsimp [k]; split <;> omega) (ih (by omega)) (.inl rfl)
        (by unfold incident k; split_ifs <;> simp_all <;> omega) (by unfold incident k; split_ifs <;> simp_all <;> omega)
  have noPair {i j : ℕ} (hi : i<n) (hj : j<n) (diff : i≠j) (non : ¬step n true i j) :
      f i≠f j ∧ ¬G.Adj (f i) (f j) :=
    ⟨fun eq => diff (p.inj i hi j hj eq),fun adj => non ((p.edge i hi j hj).mp adj)⟩
  have h02 := noPair (i:=0) (j:=2) (by omega) (by omega) (by omega) (by simp [step]; omega)
  have h04 := noPair (i:=0) (j:=4) (by omega) (by omega) (by omega) (by simp [step]; omega)
  have h24 := noPair (i:=2) (j:=4) (by omega) (by omega) (by omega) (by simp [step])
  exact (claw z _ _ _ h02.1 h04.1 h24.1 (all 0 (by omega)) (all 2 (by omega))
    (all 4 (by omega))).elim h02.2 (fun rest => rest.elim h04.2 h24.2)

theorem ecc_of_clique_core [Fintype V] (hg : G.Connected) {K : Finset V}
    (clique : ∀ x ∈ K, ∀ y ∈ K, x≠y → G.Adj x y) (dom : ∀ z, covered G K z)
    {x : V} (hx : x ∈ K) : ecc G x ≤ 2 := by
  have close (z : V) (hz : z ∈ K) : G.dist x z ≤ 1 := by
    by_cases eq : x=z
    · simp [eq]
    · exact le_of_eq (dist_eq_one_iff_adj.mpr (clique x hx z hz eq))
  apply Finset.sup_le
  intro y _
  rcases dom y with hy|⟨z,hz,e⟩
  · exact (close y hy).trans (by decide)
  · have tri : G.dist x y ≤ G.dist x z + G.dist z y := hg.dist_triangle
    rw [dist_eq_one_iff_adj.mpr e] at tri
    have bound := close z hz
    omega

#print axioms Caps.clique
#print axioms Caps.dominates
end SquarePeriphery
