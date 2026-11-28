-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Layout

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

theorem Layout.reverse {n c f} (p : Layout G n c f) :
    Layout G n c (fun i => f (n-1-i)) := by
  constructor
  · intro i hi j hj e
    have := p.inj (n-1-i) (by omega) (n-1-j) (by omega) e
    omega
  · intro i hi j hj
    rw [p.edge _ (by omega) _ (by omega)]
    cases c <;> simp [step] <;> omega

def shiftIndex (n k i : ℕ) := if i+k<n then i+k else i+k-n

theorem Layout.turn {n f} (p : Layout G n true f) {k : ℕ} (hk : k<n) :
    Layout G n true (fun i => f (shiftIndex n k i)) := by
  have within (i : ℕ) (hi : i<n) : shiftIndex n k i < n := by
    unfold shiftIndex; split <;> omega
  constructor
  · intro i hi j hj eq
    have e := p.inj _ (within i hi) _ (within j hj) eq
    simp only [shiftIndex] at e
    split_ifs at e <;> omega
  · intro i hi j hj
    rw [p.edge _ (within i hi) _ (within j hj)]
    simp [step,shiftIndex]
    split_ifs <;> omega

def putLast (f : ℕ → V) (n : ℕ) (x : V) (i : ℕ) := if i=n then x else f i

theorem Layout.addLast {n f} (p : Layout G n false f) {x : V} (out : x ∉ positions f n)
    (c : Bool) (nondeg : c=true → 0 < n) (contacts : ∀ i<n, G.Adj (f i) x ↔ i+1=n ∨ c=true ∧ i=0) :
    Layout G (n+1) c (putLast f n x) := by
  have diff (i : ℕ) (hi : i<n) : f i ≠ x :=
    fun e => out (mem_positions.mpr ⟨i,hi,e⟩)
  constructor
  · intro i hi j hj eq
    dsimp [putLast] at eq
    split_ifs at eq with h h' h'
    · omega
    · exact (diff j (by omega) eq.symm).elim
    · exact (diff i (by omega) eq).elim
    · exact p.inj i (by omega) j (by omega) eq
  · intro i hi j hj
    simp only [putLast]
    by_cases a : i=n <;> by_cases b : j=n
    · subst i; subst j; simp [step]; intro h; have := nondeg h; omega
    · subst i
      simp only [ite_true,ite_false,b]
      rw [G.adj_comm, contacts j (by omega)]
      cases c <;> simp only [step,Bool.false_eq_true,false_and,or_false,true_and,and_true] <;> omega
    · subst j
      simp only [ite_true,ite_false,a]
      rw [contacts i (by omega)]
      cases c <;> simp only [step,Bool.false_eq_true,false_and,or_false,true_and,and_true] <;> omega
    · simp only [a,b,ite_false]
      rw [p.edge i (by omega) j (by omega)]
      cases c <;> simp [step]
      omega

def Longest (G : SimpleGraph V) (m : ℕ) : Prop := ∀ k g, Layout G k false g → k≤m

theorem must_meet_other_end {m f} (p : Layout G m false f) (maximal : Longest G m)
    {x : V} (out : x ∉ positions f m) (endEdge : G.Adj (f (m-1)) x)
    (inner : ∀ i<m, 0 < i → i+1<m → ¬G.Adj (f i) x) : G.Adj (f 0) x := by
  by_contra miss
  have extended := p.addLast out false (by simp) (fun i hi => by
    simp only [Bool.false_eq_true,false_and,or_false]
    constructor
    · intro e
      by_contra no
      by_cases h : i=0
      · exact miss (h ▸ e)
      · exact inner i hi (by omega) (by omega) e
    · intro h
      have eq : i=m-1 := by omega
      simpa only [eq] using endEdge)
  have := maximal _ _ extended
  omega

variable [Fintype V]

theorem longest_closes (hg : G.Connected) {m f} (p : Layout G m false f)
    (maximal : Longest G m) (four : 4≤m) (missing : ¬saving G 2) :
    ∃ x, Layout G (m+1) true (putLast f m x) := by
  let K := positions (fun i => f (1+i)) (m-2)
  have middle := p.pathPart 1 (m-2) (by omega) (.inl rfl)
  have linkedK : linked G K := middle.prefixLinked (by omega) le_rfl
  have middleMem (i : ℕ) (hi : 0 < i) (end' : i+1<m) : f i ∈ K := by
    exact mem_positions.mpr ⟨i-1,by omega,congrArg f (by omega : 1+(i-1)=i)⟩
  have domP (z : V) (hz : z ∈ positions f m) : covered G K z := by
    obtain ⟨i,hi,rfl⟩ := mem_positions.mp hz
    by_cases left : i=0
    · subst i
      exact .inr ⟨f 1,middleMem 1 (by omega) (by omega),(p.consecutive (i:=0) (by omega)).symm⟩
    by_cases right : i=m-1
    · have eq : m-2+1=i := by omega
      exact .inr ⟨f (m-2),middleMem _ (by omega) (by omega),eq ▸ p.consecutive (by omega)⟩
    exact .inl (middleMem _ (by omega) (by omega))
  obtain ⟨col,hcol⟩ := p.bipartite (.inl rfl)
  have fail : ¬∀ z, covered G (positions f m) z → covered G K z := by
    intro safe
    apply missing
    exact extend_seed G hg (mem_positions.mpr ⟨0,by omega,rfl⟩ |> fun h => ⟨_,h⟩)
      hcol linkedK safe (by change (positions _ _).card+2 ≤ _; rw [middle.count,p.count]; omega)
  push Not at fail
  obtain ⟨x,hx,no⟩ := fail
  have out : x ∉ positions f m := fun h => no (domP x h)
  obtain ⟨z,hz,edge⟩ := hx.resolve_left out
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp hz
  have interior (j : ℕ) (_ : j<m) (hj : 0 < j) (end' : j+1<m) : ¬G.Adj (f j) x :=
    fun e => no (.inr ⟨_,middleMem j hj end',e⟩)
  have either : i=0 ∨ i=m-1 := by
    by_contra! h
    exact interior i hi (by omega) (by omega) edge
  have both : G.Adj (f 0) x ∧ G.Adj (f (m-1)) x := by
    rcases either with rfl | rfl
    · refine ⟨edge,?_⟩
      have out' : x ∉ positions (fun i => f (m-1-i)) m := by
        intro bad
        obtain ⟨j,hj,e⟩ := mem_positions.mp bad
        exact out (mem_positions.mpr ⟨_,by omega,e⟩)
      have back := must_meet_other_end p.reverse maximal out' (by simpa using edge)
        (fun j hj hp he => interior _ (by omega) (by omega) (by omega))
      simpa using back
    · exact ⟨must_meet_other_end p maximal out edge interior,edge⟩
  refine ⟨x,p.addLast out true (by omega) (fun j hj => ?_)⟩
  simp only [true_and]
  constructor
  · intro adj
    by_contra! h
    exact interior j hj (by omega) (by omega) adj
  · rintro (end' | rfl)
    · simpa only [(by omega : j=m-1)] using both.2
    · exact both.1

#print axioms longest_closes
end SquarePeriphery
