-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Claw

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

def step (n : ℕ) (closed : Bool) (i j : ℕ) : Prop :=
  i+1=j ∨ j+1=i ∨ closed=true ∧ ((i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n))

/-- Only positions strictly below the order are used. -/
structure Layout (G : SimpleGraph V) (n : ℕ) (closed : Bool) (f : ℕ → V) : Prop where
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  edge : ∀ i < n, ∀ j < n, G.Adj (f i) (f j) ↔ step n closed i j

def positions (f : ℕ → V) (n : ℕ) := (range n).image f

theorem mem_positions {n : ℕ} {f : ℕ → V} {v : V} :
    v ∈ positions f n ↔ ∃ i < n, f i = v := by simp [positions]

theorem Layout.count {n c f} (p : Layout G n c f) : (positions f n).card = n := by
  unfold positions
  rw [card_image_of_injOn,card_range]
  exact fun i hi j hj => p.inj i (mem_range.mp hi) j (mem_range.mp hj)

theorem Layout.consecutive {n c f} (p : Layout G n c f) {i : ℕ} (h : i+1 < n) :
    G.Adj (f i) (f (i+1)) := (p.edge i (by omega) _ h).mpr (.inl rfl)

theorem Layout.pathPart {n c f} (p : Layout G n c f) (start len : ℕ)
    (fits : start+len ≤ n) (openEnd : c=false ∨ len<n) :
    Layout G len false (fun i => f (start+i)) := by
  constructor
  · intro i hi j hj e
    have := p.inj (start+i) (by omega) (start+j) (by omega) e
    omega
  · intro i hi j hj
    rw [p.edge _ (by omega) _ (by omega)]
    simp only [step,Bool.false_eq_true,false_and,or_false]
    rcases openEnd with rfl | h <;> simp_all <;> omega

theorem Layout.prefixLinked {n c f} (p : Layout G n c f) {k : ℕ} (pos : 0 < k)
    (le : k ≤ n) : linked G (positions f k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa [positions] using linked_singleton G (f 0)
    | succ k =>
      have grown : positions f (k+1+1) = insert (f (k+1)) (positions f (k+1)) := by
        simp [positions,range_add_one]
      rw [grown]
      apply linked_insert G (ih (by omega) (by omega))
      exact .inr ⟨f k,mem_positions.mpr ⟨k,by omega,rfl⟩,p.consecutive (by omega)⟩

theorem Layout.bipartite {n c f} (p : Layout G n c f) (par : c=false ∨ n%2=0) :
    ∃ color, proper G (positions f n) color := by
  let color := fun x => decide (∃ i < n, f i = x ∧ i%2=0)
  have val (i : ℕ) (hi : i < n) : color (f i) = decide (i%2=0) := by
    dsimp [color]
    congr 1
    apply propext
    constructor
    · rintro ⟨j,hj,eq,ev⟩
      rwa [← p.inj j hj i hi eq]
    · exact fun h => ⟨i,hi,rfl,h⟩
  refine ⟨color,?_⟩
  intro x hx y hy adj
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_positions.mp hy
  rw [val i hi,val j hj]
  have e := (p.edge i hi j hj).mp adj
  simp only [step] at e
  have different : i%2 ≠ j%2 := by
    rcases e with e | e | ⟨hc,h⟩
    · omega
    · omega
    · have even := par.resolve_left (by simp [hc])
      rcases h with ⟨h,h'⟩ | ⟨h,h'⟩ <;> omega
  by_cases a : i%2=0 <;> by_cases b : j%2=0 <;> simp [a,b] <;> omega

theorem geodesic_layout (hg : G.Connected) (a b : V) :
    ∃ f, Layout G (G.dist a b+1) false f := by
  obtain ⟨p,d⟩ := hg.exists_walk_length_eq_dist a b
  have depth (i : ℕ) (hi : i ≤ p.length) : G.dist a (p.getVert i) = i := by
    have ub := G.dist_le (p.take i)
    have rem := G.dist_le (p.drop i)
    rw [Walk.take_length,min_eq_left hi] at ub
    rw [Walk.drop_length] at rem
    have tri : G.dist a b ≤ G.dist a (p.getVert i) + G.dist (p.getVert i) b := hg.dist_triangle
    omega
  refine ⟨p.getVert,?_⟩
  constructor
  · intro i hi j hj eq
    have h := congrArg (G.dist a) eq
    rwa [depth i (by omega), depth j (by omega)] at h
  · intro i hi j hj
    simp only [step,Bool.false_eq_true,false_and,or_false]
    constructor
    · intro e
      have t : G.dist a (p.getVert i) ≤ G.dist a (p.getVert j) + G.dist (p.getVert j) (p.getVert i) := hg.dist_triangle
      have t' : G.dist a (p.getVert j) ≤ G.dist a (p.getVert i) + G.dist (p.getVert i) (p.getVert j) := hg.dist_triangle
      rw [depth i (by omega),depth j (by omega),dist_eq_one_iff_adj.mpr e.symm] at t
      rw [depth i (by omega),depth j (by omega),dist_eq_one_iff_adj.mpr e] at t'
      have diff : i ≠ j := fun same => e.ne (congrArg p.getVert same)
      omega
    · rintro (rfl | rfl)
      · exact p.adj_getVert_succ (by omega)
      · exact (p.adj_getVert_succ (by omega)).symm

variable [Fintype V]

theorem longest_path (hg : G.Connected) :
    ∃ m f, Layout G m false f ∧ diam G+1 ≤ m ∧
      ∀ k g, Layout G k false g → k ≤ m := by
  let := hg.nonempty
  obtain ⟨a,ha⟩ := attains (ecc G)
  obtain ⟨b,hb⟩ := attains (G.dist a)
  change ecc G a = diam G at ha
  change G.dist a b = ecc G a at hb
  obtain ⟨g,hg'⟩ := geodesic_layout hg a b
  rw [hb,ha] at hg'
  let A := (range (Fintype.card V+1)).filter (fun k => ∃ g, Layout G k false g)
  have mem {k} {g} (layout : Layout G k false g) : k ∈ A := by
    have bound := card_le_univ (positions g k)
    rw [layout.count] at bound
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),g,layout⟩
  obtain ⟨m,hm,top⟩ := A.exists_max_image id ⟨_,mem hg'⟩
  obtain ⟨f,hf⟩ := (mem_filter.mp hm).2
  exact ⟨m,f,hf,top _ (mem hg'),fun _ _ h => top _ (mem h)⟩

#print axioms longest_path
end SquarePeriphery
