-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Metric

@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def covered (K : Finset V) (x : V) : Prop := x ∈ K ∨ ∃ k ∈ K, G.Adj k x
def linked (K : Finset V) : Prop := (G.induce (K : Set V)).Connected
def proper (P : Finset V) (f : V → Bool) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, G.Adj x y → f x ≠ f y

omit [Fintype V] in
theorem covered_insert {K : Finset V} {a x : V} (h : covered G K x) :
    covered G (insert a K) x := by
  rcases h with h | ⟨k,hk,adj⟩
  · exact Or.inl (mem_insert_of_mem h)
  · exact Or.inr ⟨k,mem_insert_of_mem hk,adj⟩

omit [Fintype V] in
theorem linked_insert {K : Finset V} {a : V} (conn : linked G K) (ha : covered G K a) :
    linked G (insert a K) := by
  rcases ha with h | ⟨k,hk,edge⟩
  · simpa only [insert_eq_of_mem h] using conn
  let S : Finset V := insert a K
  let base : (S : Set V) := ⟨k,mem_insert_of_mem hk⟩
  let inc : G.induce (K : Set V) →g G.induce (S : Set V) := {
    toFun := fun x => ⟨x.val,mem_insert_of_mem x.property⟩
    map_rel' := fun h => h }
  have reach (x : (S : Set V)) : (G.induce (S : Set V)).Reachable x base := by
    rcases mem_insert.mp x.property with eq | old
    · exact Adj.reachable (show G.Adj x.val k from eq ▸ edge.symm)
    · exact ((conn.preconnected ⟨x.val,old⟩ ⟨k,hk⟩).map inc)
  let : Nonempty (S : Set V) := ⟨base⟩
  exact {preconnected := fun x y => (reach x).trans (reach y).symm}

omit [Fintype V] in
theorem crosses {A : V → Prop} (hg : G.Connected) {u v : V} (hu : A u) (hv : ¬A v) :
    ∃ a b, A a ∧ ¬ A b ∧ G.Adj a b := by
  by_contra! missing
  obtain ⟨p⟩ := hg u v
  apply hv
  induction p with
  | nil => exact hu
  | cons e p ih => exact ih (by by_contra h; exact missing _ _ hu h e) hv

omit [Fintype V] in
theorem append_color {P : Finset V} {f : V → Bool} {y : V} (old : proper G P f)
    (fresh : y ∉ P) (c : Bool) (mono : ∀ x ∈ P, G.Adj x y → f x = c) :
    proper G (insert y P) (fun x => if x = y then !c else f x) := by
  intro a ha b hb edge
  rcases mem_insert.mp ha with rfl | origA
  · have by' := edge.ne.symm
    have oldb := (mem_insert.mp hb).resolve_left by'
    simp [by',mono b oldb edge.symm]
  · have ay : a ≠ y := fun eq => fresh (eq ▸ origA)
    rcases mem_insert.mp hb with rfl | hb
    · simp [ay,mono a origA edge]
    · have by' : b ≠ y := fun eq => fresh (eq ▸ hb)
      simpa [ay,by'] using old a origA b hb edge

/-- A partial bipartite set with a connected set covering its closed neighborhood
retains its cardinality advantage when extended to a connected dominating set. -/
private theorem extend_active (hg : G.Connected) (s : ℕ) (P K : Finset V) (r : V) (f : V → Bool)
    (color : proper G P f) (conn : linked G K) (adv : K.card+s ≤ P.card)
    (dom : ∀ x ∈ P, covered G K x) (active : r ∈ P)
    (guard : ∀ y, ¬covered G K y → ∀ x ∈ P, G.Adj x y → x = r) :
    ∃ P' K' : Finset V, K ⊆ K' ∧ P ⊆ P' ∧ (∃ f', proper G P' f') ∧ linked G K' ∧
      (∀ y, covered G K' y) ∧ K'.card+s ≤ P'.card := by
  by_cases done : ∀ y, covered G K y
  · exact ⟨P,K,Subset.rfl,Subset.rfl,⟨f,color⟩,conn,done,adv⟩
  have grow : ∃ y a c, ¬covered G K y ∧ covered G K a ∧ G.Adj a y ∧
      (∀ x ∈ P, G.Adj x y → f x = c) ∧
      (∀ w, ¬covered G (insert a K) w → ∀ x ∈ P, ¬ G.Adj x w) := by
    by_cases needed : ∃ w, ¬covered G K w ∧ ∃ x ∈ P, G.Adj x w
    · obtain ⟨y,hy,x,hx,e⟩ := needed
      have eq := guard y hy x hx e
      subst x
      refine ⟨y,r,f r,hy,dom r active,e,fun v hv ev => congrArg f (guard y hy v hv ev),?_⟩
      intro w hw v hv ev
      have old : ¬covered G K w := fun h => hw (covered_insert G h)
      have eq := guard w old v hv ev
      subst v
      exact hw (Or.inr ⟨r,mem_insert_self _ _,ev⟩)
    · obtain ⟨v,hv⟩ := not_forall.mp done
      obtain ⟨a,y,ha,hy,e⟩ := crosses G hg (dom r active) hv
      have none (w : V) (hn : ¬covered G K w) (x : V) (hx : x ∈ P) (edge : G.Adj x w) :
          False := needed ⟨w,hn,x,hx,edge⟩
      exact ⟨y,a,false,hy,ha,e,fun x hx edge => (none y hy x hx edge).elim,
        fun w hw x hx edge => none w (fun old => hw (covered_insert G old)) x hx edge⟩
  obtain ⟨y,a,c,hy,ha,e,mono,cleared⟩ := grow
  have outside : y ∉ P := fun h => hy (dom y h)
  have count := card_insert_of_notMem outside
  have pay := card_insert_le a K
  have dom' : ∀ x ∈ insert y P, covered G (insert a K) x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact Or.inr ⟨a,mem_insert_self _ _,e⟩
    · exact covered_insert G (dom x h)
  have guard' : ∀ w, ¬covered G (insert a K) w →
      ∀ x ∈ insert y P, G.Adj x w → x = y := by
    intro w hw x hx edge
    rcases mem_insert.mp hx with rfl | h
    · rfl
    · exact (cleared w hw x h edge).elim
  obtain ⟨P',K',hk,hp,col,con,done,bound⟩ := extend_active hg s (insert y P) (insert a K) y _
    (append_color G color outside c mono) (linked_insert G conn ha) (by omega) dom'
    (mem_insert_self _ _) guard'
  exact ⟨P',K',(subset_insert _ _).trans hk,(subset_insert _ _).trans hp,col,con,done,bound⟩
termination_by Fintype.card V - P.card
decreasing_by
  have hc := card_le_univ (insert y P)
  omega

theorem extend_seed (hg : G.Connected) {P K : Finset V} (inh : P.Nonempty)
    {f : V → Bool} (color : proper G P f) (conn : linked G K)
    (safe : ∀ y, covered G P y → covered G K y) {s : ℕ} (adv : K.card+s ≤ P.card) :
    ∃ P' K' : Finset V, (∃ f', proper G P' f') ∧ linked G K' ∧
      (∀ y, covered G K' y) ∧ K'.card+s ≤ P'.card := by
  obtain ⟨r,hr⟩ := inh
  obtain ⟨P',K',_,_,col,con,done,bound⟩ := extend_active G hg s P K r f color conn adv (fun x hx => safe x (.inl hx)) hr
    (fun y hy x hx edge => (hy (safe y (.inr ⟨x,hx,edge⟩))).elim)
  exact ⟨P',K',col,con,done,bound⟩

def saving (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ P K : Finset V, (∃ f, proper G P f) ∧ linked G K ∧
    (∀ y, covered G K y) ∧ K.card+s ≤ P.card

omit [Fintype V] in
theorem linked_singleton (a : V) : linked G {a} := by
    let : Nonempty (({a} : Finset V) : Set V) := ⟨⟨a,mem_singleton_self _⟩⟩
    refine {preconnected := ?_}
    intro x y
    have eq : x = y := Subtype.ext ((mem_singleton.mp x.property).trans (mem_singleton.mp y.property).symm)
    exact eq ▸ .refl _

/-- Every vertex belongs to a connected dominating set one smaller than a
two-colorable set. In the equality case this core is minimum. -/
theorem rooted_saving [Nontrivial V] (hg : G.Connected) (a : V) :
    ∃ P K : Finset V, a ∈ K ∧ a ∈ P ∧ (∃ f, proper G P f) ∧ linked G K ∧
      (∀ y, covered G K y) ∧ K.card+1 ≤ P.card := by
  obtain ⟨b,edge⟩ := (G.degree_pos_iff_exists_adj a).mp (hg.preconnected.degree_pos_of_nontrivial a)
  let K : Finset V := {a}
  let P := insert b K
  have conn : linked G K := linked_singleton G a
  have old : proper G K (fun _ => false) := by
    intro x hx y hy e
    exact (e.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
  have fresh : b ∉ K := fun h => edge.ne (mem_singleton.mp h).symm
  have col := append_color G old fresh false (by simp)
  have dom : ∀ x ∈ P, covered G K x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | orig
    · exact Or.inr ⟨a,mem_singleton_self _,edge⟩
    · exact Or.inl orig
  have guard : ∀ y, ¬covered G K y → ∀ x ∈ P, G.Adj x y → x = b := by
    intro y hy x hx e
    rcases mem_insert.mp hx with same | old
    · exact same
    · exact (hy (.inr ⟨x,old,e⟩)).elim
  obtain ⟨P',K',hk,hp,col',conn',dom',adv⟩ := extend_active G hg 1 P K b _ col conn
    (by simp [P,fresh]) dom (mem_insert_self _ _) guard
  exact ⟨P',K',hk (mem_singleton_self _),hp (mem_insert_of_mem (mem_singleton_self _)),
    col',conn',dom',adv⟩

theorem one_saving [Nontrivial V] (hg : G.Connected) : saving G 1 := by
  obtain ⟨a⟩ := hg.nonempty
  obtain ⟨P,K,_,_,h⟩ := rooted_saving G hg a
  exact ⟨P,K,h⟩

#print axioms rooted_saving
#print axioms one_saving
#print axioms extend_seed
end SquarePeriphery
