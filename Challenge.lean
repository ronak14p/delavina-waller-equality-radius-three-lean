-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
@[expose] public section
noncomputable section
namespace SquarePeriphery
open SimpleGraph Finset
open scoped Classical
section
variable {V : Type*}
variable [Fintype V]
def ecc (G : SimpleGraph V) (x : V) := univ.sup fun y => G.dist x y
def diam (G : SimpleGraph V) := univ.sup (ecc G)
theorem ecc_le_diam (G : SimpleGraph V) (u : V) : ecc G u ≤ diam G := le_sup (f := ecc G) (mem_univ u)
theorem attains {W : Type*} [Fintype W] [Nonempty W] (f : W → ℕ) : ∃ v, f v = univ.sup f := by
  obtain ⟨v,hv,hmax⟩ := (univ : Finset W).exists_max_image f univ_nonempty; exact ⟨v,le_antisymm (le_sup hv) (Finset.sup_le hmax)⟩
end
section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
-- Connected domination and induced bipartite sets
def covered (K : Finset V) (x : V) : Prop := x ∈ K ∨ ∃ k ∈ K, G.Adj k x
def linked (K : Finset V) : Prop := (G.induce (K : Set V)).Connected
def proper (P : Finset V) (f : V → Bool) : Prop := ∀ x ∈ P, ∀ y ∈ P, G.Adj x y → f x ≠ f y
omit [Fintype V] in theorem covered_insert {K : Finset V} {a x : V} (h : covered G K x) : covered G (insert a K) x := by
  rcases h with h | ⟨k,hk,adj⟩
  · exact Or.inl (mem_insert_of_mem h)
  · exact Or.inr ⟨k,mem_insert_of_mem hk,adj⟩
omit [Fintype V] in theorem linked_insert {K : Finset V} {a : V} (conn : linked G K) (ha : covered G K a) : linked G (insert a K) := by
  rcases ha with h | ⟨k,hk,edge⟩
  · simpa only [insert_eq_of_mem h] using conn
  let S : Finset V := insert a K; let base : (S : Set V) := ⟨k,mem_insert_of_mem hk⟩; let inc : G.induce (K : Set V) →g G.induce (S : Set V) := {
    toFun := fun x => ⟨x.val,mem_insert_of_mem x.property⟩
    map_rel' := fun h => h }
  have reach (x : (S : Set V)) : (G.induce (S : Set V)).Reachable x base := by
    rcases mem_insert.mp x.property with eq | old
    · exact Adj.reachable (show G.Adj x.val k from eq ▸ edge.symm)
    · exact ((conn.preconnected ⟨x.val,old⟩ ⟨k,hk⟩).map inc)
  let : Nonempty (S : Set V) := ⟨base⟩; exact {preconnected := fun x y => (reach x).trans (reach y).symm}
omit [Fintype V] in theorem crosses {A : V → Prop} (hg : G.Connected) {u v : V} (hu : A u) (hv : ¬A v) : ∃ a b, A a ∧ ¬ A b ∧ G.Adj a b := by
  by_contra! missing; obtain ⟨p⟩ := hg u v; apply hv; induction p with
  | nil => exact hu
  | cons e p ih => exact ih (by by_contra h; exact missing _ _ hu h e) hv
omit [Fintype V] in
theorem append_color {P : Finset V} {f : V → Bool} {y : V} (old : proper G P f) (fresh : y ∉ P) (c : Bool) (mono : ∀ x ∈ P, G.Adj x y → f x = c) :
    proper G (insert y P) (fun x => if x = y then !c else f x) := by
  intro a ha b hb edge; rcases mem_insert.mp ha with rfl | origA
  · have by' := edge.ne.symm; have oldb := (mem_insert.mp hb).resolve_left by'; simp [by',mono b oldb edge.symm]
  · have ay : a ≠ y := fun eq => fresh (eq ▸ origA); rcases mem_insert.mp hb with rfl | hb
    · simp [ay,mono a origA edge]
    · have by' : b ≠ y := fun eq => fresh (eq ▸ hb); simpa [ay,by'] using old a origA b hb edge
private theorem extend_active (hg : G.Connected) (s : ℕ) (P K : Finset V) (r : V) (f : V → Bool) (color : proper G P f) (conn : linked G K) (adv : K.card+s ≤ P.card)
    (dom : ∀ x ∈ P, covered G K x) (active : r ∈ P) (guard : ∀ y, ¬covered G K y → ∀ x ∈ P, G.Adj x y → x = r) :
    ∃ P' K' : Finset V, K ⊆ K' ∧ P ⊆ P' ∧ (∃ f', proper G P' f') ∧ linked G K' ∧ (∀ y, covered G K' y) ∧ K'.card+s ≤ P'.card := by
  by_cases done : ∀ y, covered G K y
  · exact ⟨P,K,Subset.rfl,Subset.rfl,⟨f,color⟩,conn,done,adv⟩
  have grow : ∃ y a c, ¬covered G K y ∧ covered G K a ∧ G.Adj a y ∧ (∀ x ∈ P, G.Adj x y → f x = c) ∧ (∀ w, ¬covered G (insert a K) w → ∀ x ∈ P, ¬ G.Adj x w) := by
    by_cases needed : ∃ w, ¬covered G K w ∧ ∃ x ∈ P, G.Adj x w
    · obtain ⟨y,hy,x,hx,e⟩ := needed; have eq := guard y hy x hx e; subst x; refine ⟨y,r,f r,hy,dom r active,e,fun v hv ev => congrArg f (guard y hy v hv ev),?_⟩
      intro w hw v hv ev; have old : ¬covered G K w := fun h => hw (covered_insert G h); have eq := guard w old v hv ev; subst v; exact hw (Or.inr ⟨r,mem_insert_self _ _,ev⟩)
    · obtain ⟨v,hv⟩ := not_forall.mp done; obtain ⟨a,y,ha,hy,e⟩ := crosses G hg (dom r active) hv; have none (w : V) (hn : ¬covered G K w) (x : V) (hx : x ∈ P) (edge : G.Adj x w) :
          False := needed ⟨w,hn,x,hx,edge⟩
      exact ⟨y,a,false,hy,ha,e,fun x hx edge => (none y hy x hx edge).elim, fun w hw x hx edge => none w (fun old => hw (covered_insert G old)) x hx edge⟩
  obtain ⟨y,a,c,hy,ha,e,mono,cleared⟩ := grow; have outside : y ∉ P := fun h => hy (dom y h); have count := card_insert_of_notMem outside; have pay := card_insert_le a K
  have dom' : ∀ x ∈ insert y P, covered G (insert a K) x := by
    intro x hx; rcases mem_insert.mp hx with rfl | h
    · exact Or.inr ⟨a,mem_insert_self _ _,e⟩
    · exact covered_insert G (dom x h)
  have guard' : ∀ w, ¬covered G (insert a K) w → ∀ x ∈ insert y P, G.Adj x w → x = y := by grind (gen := 3) (splits := 5)
  obtain ⟨P',K',hk,hp,col,con,done,bound⟩ := extend_active hg s (insert y P) (insert a K) y _ (append_color G color outside c mono) (linked_insert G conn ha) (by omega) dom'
    (mem_insert_self _ _) guard'
  exact ⟨P',K',(subset_insert _ _).trans hk,(subset_insert _ _).trans hp,col,con,done,bound⟩
termination_by Fintype.card V - P.card
decreasing_by
  have hc := card_le_univ (insert y P); omega
theorem extend_seed (hg : G.Connected) {P K : Finset V} (inh : P.Nonempty) {f : V → Bool} (color : proper G P f) (conn : linked G K)
    (safe : ∀ y, covered G P y → covered G K y) {s : ℕ} (adv : K.card+s ≤ P.card) : ∃ P' K' : Finset V, (∃ f', proper G P' f') ∧ linked G K' ∧
      (∀ y, covered G K' y) ∧ K'.card+s ≤ P'.card := by
  obtain ⟨r,hr⟩ := inh; obtain ⟨P',K',_,_,col,con,done,bound⟩ := extend_active G hg s P K r f color conn adv (fun x hx => safe x (.inl hx)) hr
    (fun y hy x hx edge => (hy (safe y (.inr ⟨x,hx,edge⟩))).elim)
  exact ⟨P',K',col,con,done,bound⟩
def saving (G : SimpleGraph V) (s : ℕ) : Prop := ∃ P K : Finset V, (∃ f, proper G P f) ∧ linked G K ∧ (∀ y, covered G K y) ∧ K.card+s ≤ P.card
omit [Fintype V] in theorem linked_singleton (a : V) : linked G {a} := by
    let : Nonempty (({a} : Finset V) : Set V) := ⟨⟨a,mem_singleton_self _⟩⟩; refine {preconnected := ?_}; intro x y
    have eq : x = y := Subtype.ext ((mem_singleton.mp x.property).trans (mem_singleton.mp y.property).symm); exact eq ▸ .refl _
theorem rooted_saving [Nontrivial V] (hg : G.Connected) (a : V) : ∃ P K : Finset V, a ∈ K ∧ a ∈ P ∧ (∃ f, proper G P f) ∧ linked G K ∧
      (∀ y, covered G K y) ∧ K.card+1 ≤ P.card := by
  obtain ⟨b,edge⟩ := (G.degree_pos_iff_exists_adj a).mp (hg.preconnected.degree_pos_of_nontrivial a); let K : Finset V := {a}; let P := insert b K
  have conn : linked G K := linked_singleton G a; have old : proper G K (fun _ => false) := by
    intro x hx y hy e; exact (e.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
  have fresh : b ∉ K := fun h => edge.ne (mem_singleton.mp h).symm; have col := append_color G old fresh false (by simp); have dom : ∀ x ∈ P, covered G K x := by
    intro x hx; rcases mem_insert.mp hx with rfl | orig
    · exact Or.inr ⟨a,mem_singleton_self _,edge⟩
    · exact Or.inl orig
  have guard : ∀ y, ¬covered G K y → ∀ x ∈ P, G.Adj x y → x = b := by
    intro y hy x hx e; rcases mem_insert.mp hx with same | old
    · exact same
    · exact (hy (.inr ⟨x,old,e⟩)).elim
  obtain ⟨P',K',hk,hp,col',conn',dom',adv⟩ := extend_active G hg 1 P K b _ col conn (by simp [P,fresh]) dom (mem_insert_self _ _) guard
  exact ⟨P',K',hk (mem_singleton_self _),hp (mem_insert_of_mem (mem_singleton_self _)), col',conn',dom',adv⟩
theorem one_saving [Nontrivial V] (hg : G.Connected) : saving G 1 := by obtain ⟨a⟩ := hg.nonempty; obtain ⟨P,K,_,_,h⟩ := rooted_saving G hg a; exact ⟨P,K,h⟩
omit [Fintype V] in -- The additional vertex supplied by a claw
private theorem same_pair (M : Finset V) (h : M.card = 3) (f : V → Bool) : ∃ t ∈ M, ∃ c, ∀ z ∈ M, z ≠ t → f z = c := by
  obtain ⟨a,b,d,ab,ad,bd,rfl⟩ := card_eq_three.mp h; by_cases h : f a = f b
  · exact ⟨d,by simp,f a,by simp_all⟩
  by_cases h' : f a = f d
  · exact ⟨b,by simp,f a,by simp_all⟩
  have eq : f b = f d := (by cases ha : f a <;> cases hb : f b <;> cases hd : f d <;> simp_all); exact ⟨a,by simp,f b,by simp_all⟩
private theorem three_saving (hg : G.Connected) (K M : Finset V) (f : V → Bool) (three : M.card = 3) (apart : Disjoint K M) (conn : linked G K)
    (close : ∀ x ∈ M, covered G K x) (color : proper G (K ∪ M) f) : saving G 2 := by
  obtain ⟨t,ht,c,mono⟩ := same_pair M three f; let P := K ∪ M; let B := insert t K; have unionCount : P.card = K.card+M.card := card_union_of_disjoint apart
  by_cases safe : ∀ y, covered G P y → covered G B y
  · have grow := card_insert_le t K; exact extend_seed G hg (P := P) (K := B) ⟨t,mem_union_right _ ht⟩ color (linked_insert G conn (close t ht)) safe (by dsimp [B]; omega)
  push Not at safe; obtain ⟨y,contact,uncovered⟩ := safe; have oldCover (x : V) (hx : x ∈ P) : covered G K x := by exact (mem_union.mp hx).elim Or.inl (close x)
  have fresh : y ∉ P := fun h => uncovered (covered_insert G (oldCover y h)); obtain ⟨a,ha,edge⟩ := contact.resolve_left fresh
  have leavesOnly (w : V) (hw : w ∈ P) (hwy : G.Adj w y) : w ∈ M ∧ w ≠ t := by
    have noK : w ∉ K := fun hk => uncovered (.inr ⟨w,mem_insert_of_mem hk,hwy⟩)
    exact ⟨(mem_union.mp hw).resolve_left noK,fun eq => uncovered (.inr ⟨w,mem_insert.mpr (.inl eq),hwy⟩)⟩
  obtain ⟨am,_⟩ := leavesOnly a ha edge; have monoAll (w : V) (hw : w ∈ P) (hwy : G.Adj w y) : f w = c := (leavesOnly w hw hwy).elim (mono w)
  let K' := insert a K; let M' := insert y (M.erase a); have enlarged : K' ∪ M' = insert y P := by ext v; simp [K',M',P]; grind
  have newM : M'.card = 3 := (by grind (gen := 3) (splits := 5)); have separate : Disjoint K' M' := by
    apply Finset.disjoint_left.mpr; intro w hw hm; rcases mem_insert.mp hm with rfl | hm
    · rcases mem_insert.mp hw with rfl | yk
      · exact edge.ne rfl
      · exact fresh (mem_union_left _ yk)
    · rcases mem_insert.mp hw with rfl | wk
      · exact (mem_erase.mp hm).1 rfl
      · exact Finset.disjoint_left.mp apart wk (mem_of_mem_erase hm)
  refine three_saving hg K' M' (fun x => if x = y then !c else f x) newM separate (linked_insert G conn (close a am)) ?_ ?_
  · intro x h; rcases mem_insert.mp h with rfl | h
    · exact .inr ⟨a,mem_insert_self _ _,edge⟩
    · exact covered_insert G (close x (mem_of_mem_erase h))
  · rw [enlarged]; exact append_color G color fresh c monoAll
termination_by Fintype.card V - (K ∪ M).card
decreasing_by
  rw [enlarged,card_insert_of_notMem fresh]; have h := card_le_univ (insert y P); rw [card_insert_of_notMem fresh] at h
  change Fintype.card V - (P.card + 1) < Fintype.card V - P.card; omega
theorem claw_saving (hg : G.Connected) {a : V} (M : Finset V) (hM : M.card = 3) (star : ∀ x ∈ M, G.Adj a x) (indep : ∀ x ∈ M, ∀ y ∈ M, ¬G.Adj x y) : saving G 2 := by
  let K : Finset V := {a}; have notMem : a ∉ M := fun h => (star a h).ne rfl; have sep : Disjoint K M := by simpa [K] using notMem
  apply three_saving G hg K M (fun x => decide (x = a)) hM sep (linked_singleton G a) (fun x hx => .inr ⟨a,mem_singleton_self _,star x hx⟩)
  intro x hx y hy adj; rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with j | j
  · exact (adj.ne ((mem_singleton.mp h).trans (mem_singleton.mp j).symm)).elim
  · have eq := mem_singleton.mp h; have diff : y ≠ a := fun e => notMem (e ▸ j); simp [eq,diff]
  · have eq := mem_singleton.mp j; have diff : x ≠ a := fun e => notMem (e ▸ h); simp [eq,diff]
  · exact (indep x h y j adj).elim
end
section
variable {V : Type*} {G : SimpleGraph V}
-- Induced paths and cycles
def step (n : ℕ) (closed : Bool) (i j : ℕ) : Prop := i+1=j ∨ j+1=i ∨ closed=true ∧ ((i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n))
structure Layout (G : SimpleGraph V) (n : ℕ) (closed : Bool) (f : ℕ → V) : Prop where
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  edge : ∀ i < n, ∀ j < n, G.Adj (f i) (f j) ↔ step n closed i j
def positions (f : ℕ → V) (n : ℕ) := (range n).image f
theorem mem_positions {n : ℕ} {f : ℕ → V} {v : V} : v ∈ positions f n ↔ ∃ i < n, f i = v := by simp [positions]
theorem Layout.count {n c f} (p : Layout G n c f) : (positions f n).card = n := by
  unfold positions; rw [card_image_of_injOn,card_range]; exact fun i hi j hj => p.inj i (mem_range.mp hi) j (mem_range.mp hj)
theorem Layout.consecutive {n c f} (p : Layout G n c f) {i : ℕ} (h : i+1 < n) : G.Adj (f i) (f (i+1)) := (p.edge i (by omega) _ h).mpr (.inl rfl)
theorem Layout.pathPart {n c f} (p : Layout G n c f) (start len : ℕ) (fits : start+len ≤ n) (openEnd : c=false ∨ len<n) : Layout G len false (fun i => f (start+i)) := by
  constructor
  · intro i hi j hj e; have := p.inj (start+i) (by omega) (start+j) (by omega) e; omega
  · intro i hi j hj; rw [p.edge _ (by omega) _ (by omega)]; simp only [step,Bool.false_eq_true,false_and,or_false]; rcases openEnd with rfl | h <;> simp_all <;> omega
theorem Layout.prefixLinked {n c f} (p : Layout G n c f) {k : ℕ} (pos : 0 < k) (le : k ≤ n) : linked G (positions f k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa [positions] using linked_singleton G (f 0)
    | succ k =>
      have grown : positions f (k+1+1) = insert (f (k+1)) (positions f (k+1)) := by simp [positions,range_add_one]
      rw [grown]; apply linked_insert G (ih (by omega) (by omega)); exact .inr ⟨f k,mem_positions.mpr ⟨k,by omega,rfl⟩,p.consecutive (by omega)⟩
theorem Layout.bipartite {n c f} (p : Layout G n c f) (par : c=false ∨ n%2=0) : ∃ color, proper G (positions f n) color := by
  let color := fun x => decide (∃ i < n, f i = x ∧ i%2=0); have val (i : ℕ) (hi : i < n) : color (f i) = decide (i%2=0) := by
    dsimp [color]; congr 1; apply propext; constructor
    · rintro ⟨j,hj,eq,ev⟩; rwa [← p.inj j hj i hi eq]
    · exact fun h => ⟨i,hi,rfl,h⟩
  refine ⟨color,?_⟩; intro x hx y hy adj; obtain ⟨i,hi,rfl⟩ := mem_positions.mp hx; obtain ⟨j,hj,rfl⟩ := mem_positions.mp hy; rw [val i hi,val j hj]
  have e := (p.edge i hi j hj).mp adj; simp only [step] at e; have different : i%2 ≠ j%2 := by grind (gen := 3) (splits := 5)
  by_cases a : i%2=0 <;> by_cases b : j%2=0 <;> simp [a,b] <;> omega
theorem geodesic_layout (hg : G.Connected) (a b : V) : ∃ f, Layout G (G.dist a b+1) false f := by
  obtain ⟨p,d⟩ := hg.exists_walk_length_eq_dist a b; have depth (i : ℕ) (hi : i ≤ p.length) : G.dist a (p.getVert i) = i := by
    have ub := G.dist_le (p.take i); have rem := G.dist_le (p.drop i); rw [Walk.take_length,min_eq_left hi] at ub; rw [Walk.drop_length] at rem
    have tri : G.dist a b ≤ G.dist a (p.getVert i) + G.dist (p.getVert i) b := hg.dist_triangle; omega
  refine ⟨p.getVert,?_⟩; constructor
  · intro i hi j hj eq; have h := congrArg (G.dist a) eq; rwa [depth i (by omega), depth j (by omega)] at h
  · intro i hi j hj; simp only [step,Bool.false_eq_true,false_and,or_false]; constructor
    · intro e; have t : G.dist a (p.getVert i) ≤ G.dist a (p.getVert j) + G.dist (p.getVert j) (p.getVert i) := hg.dist_triangle
      have t' : G.dist a (p.getVert j) ≤ G.dist a (p.getVert i) + G.dist (p.getVert i) (p.getVert j) := hg.dist_triangle
      rw [depth i (by omega),depth j (by omega),dist_eq_one_iff_adj.mpr e.symm] at t; rw [depth i (by omega),depth j (by omega),dist_eq_one_iff_adj.mpr e] at t'
      have diff : i ≠ j := fun same => e.ne (congrArg p.getVert same); omega
    · rintro (rfl | rfl)
      · exact p.adj_getVert_succ (by omega)
      · exact (p.adj_getVert_succ (by omega)).symm
variable [Fintype V]
theorem longest_path (hg : G.Connected) : ∃ m f, Layout G m false f ∧ diam G+1 ≤ m ∧ ∀ k g, Layout G k false g → k ≤ m := by
  let := hg.nonempty; obtain ⟨a,ha⟩ := attains (ecc G); obtain ⟨b,hb⟩ := attains (G.dist a); change ecc G a = diam G at ha; change G.dist a b = ecc G a at hb
  obtain ⟨g,hg'⟩ := geodesic_layout hg a b; rw [hb,ha] at hg'; let A := (range (Fintype.card V+1)).filter (fun k => ∃ g, Layout G k false g)
  have mem {k} {g} (layout : Layout G k false g) : k ∈ A := by
    have bound := card_le_univ (positions g k); rw [layout.count] at bound; exact mem_filter.mpr ⟨mem_range.mpr (by omega),g,layout⟩
  obtain ⟨m,hm,top⟩ := A.exists_max_image id ⟨_,mem hg'⟩; obtain ⟨f,hf⟩ := (mem_filter.mp hm).2; exact ⟨m,f,hf,top _ (mem hg'),fun _ _ h => top _ (mem h)⟩
end
section
variable {V : Type*} {G : SimpleGraph V}
theorem Layout.reverse {n c f} (p : Layout G n c f) : Layout G n c (fun i => f (n-1-i)) := by
  constructor
  · intro i hi j hj e; have := p.inj (n-1-i) (by omega) (n-1-j) (by omega) e; omega
  · intro i hi j hj; rw [p.edge _ (by omega) _ (by omega)]; cases c <;> simp [step] <;> omega
def shiftIndex (n k i : ℕ) := if i+k<n then i+k else i+k-n
theorem Layout.turn {n f} (p : Layout G n true f) {k : ℕ} (hk : k<n) : Layout G n true (fun i => f (shiftIndex n k i)) := by
  have within (i : ℕ) (hi : i<n) : shiftIndex n k i < n := by unfold shiftIndex; split <;> omega
  constructor
  · intro i hi j hj eq; have e := p.inj _ (within i hi) _ (within j hj) eq; simp only [shiftIndex] at e; split_ifs at e <;> omega
  · intro i hi j hj; rw [p.edge _ (within i hi) _ (within j hj)]; simp [step,shiftIndex]; split_ifs <;> omega
def putLast (f : ℕ → V) (n : ℕ) (x : V) (i : ℕ) := if i=n then x else f i
theorem Layout.addLast {n f} (p : Layout G n false f) {x : V} (out : x ∉ positions f n)
    (c : Bool) (nondeg : c=true → 0 < n) (contacts : ∀ i<n, G.Adj (f i) x ↔ i+1=n ∨ c=true ∧ i=0) : Layout G (n+1) c (putLast f n x) := by
  have diff (i : ℕ) (hi : i<n) : f i ≠ x := fun e => out (mem_positions.mpr ⟨i,hi,e⟩)
  constructor
  · intro i hi j hj eq; dsimp [putLast] at eq; split_ifs at eq with h h' h'
    · omega
    · exact (diff j (by omega) eq.symm).elim
    · exact (diff i (by omega) eq).elim
    · exact p.inj i (by omega) j (by omega) eq
  · intro i hi j hj; simp only [putLast]; by_cases a : i=n <;> by_cases b : j=n
    · subst i; subst j; simp [step]; intro h; have := nondeg h; omega
    · subst i; simp only [ite_true,ite_false,b]; rw [G.adj_comm, contacts j (by omega)]
      cases c <;> simp only [step,Bool.false_eq_true,false_and,or_false,true_and,and_true] <;> omega
    · subst j; simp only [ite_true,ite_false,a]; rw [contacts i (by omega)]; cases c <;> simp only [step,Bool.false_eq_true,false_and,or_false,true_and,and_true] <;> omega
    · simp only [a,b,ite_false]; rw [p.edge i (by omega) j (by omega)]; cases c <;> simp [step]; omega
def Longest (G : SimpleGraph V) (m : ℕ) : Prop := ∀ k g, Layout G k false g → k≤m
theorem must_meet_other_end {m f} (p : Layout G m false f) (maximal : Longest G m) {x : V} (out : x ∉ positions f m) (endEdge : G.Adj (f (m-1)) x)
    (inner : ∀ i<m, 0 < i → i+1<m → ¬G.Adj (f i) x) : G.Adj (f 0) x := by
  by_contra miss; have extended := p.addLast out false (by simp) (fun i hi => by grind (gen := 3) (splits := 5)); have := maximal _ _ extended; omega
variable [Fintype V]
theorem longest_closes (hg : G.Connected) {m f} (p : Layout G m false f) (maximal : Longest G m) (four : 4≤m) (missing : ¬saving G 2) :
    ∃ x, Layout G (m+1) true (putLast f m x) := by
  let K := positions (fun i => f (1+i)) (m-2); have middle := p.pathPart 1 (m-2) (by omega) (.inl rfl); have linkedK : linked G K := middle.prefixLinked (by omega) le_rfl
  have middleMem (i : ℕ) (hi : 0 < i) (end' : i+1<m) : f i ∈ K := by exact mem_positions.mpr ⟨i-1,by omega,congrArg f (by omega : 1+(i-1)=i)⟩
  have domP (z : V) (hz : z ∈ positions f m) : covered G K z := by
    obtain ⟨i,hi,rfl⟩ := mem_positions.mp hz; by_cases left : i=0
    · subst i; exact .inr ⟨f 1,middleMem 1 (by omega) (by omega),(p.consecutive (i:=0) (by omega)).symm⟩
    by_cases right : i=m-1
    · have eq : m-2+1=i := (by omega); exact .inr ⟨f (m-2),middleMem _ (by omega) (by omega),eq ▸ p.consecutive (by omega)⟩
    exact .inl (middleMem _ (by omega) (by omega))
  obtain ⟨col,hcol⟩ := p.bipartite (.inl rfl); have fail : ¬∀ z, covered G (positions f m) z → covered G K z := by
    intro safe; apply missing; exact extend_seed G hg (mem_positions.mpr ⟨0,by omega,rfl⟩ |> fun h => ⟨_,h⟩)
      hcol linkedK safe (by change (positions _ _).card+2 ≤ _; rw [middle.count,p.count]; omega)
  push Not at fail; obtain ⟨x,hx,no⟩ := fail; have out : x ∉ positions f m := fun h => no (domP x h); obtain ⟨z,hz,edge⟩ := hx.resolve_left out
  obtain ⟨i,hi,rfl⟩ := mem_positions.mp hz; have interior (j : ℕ) (_ : j<m) (hj : 0 < j) (end' : j+1<m) : ¬G.Adj (f j) x := fun e => no (.inr ⟨_,middleMem j hj end',e⟩)
  have either : i=0 ∨ i=m-1 := (by grind (gen := 3) (splits := 5)); have both : G.Adj (f 0) x ∧ G.Adj (f (m-1)) x := by
    rcases either with rfl | rfl
    · refine ⟨edge,?_⟩; have out' : x ∉ positions (fun i => f (m-1-i)) m := by intro bad; obtain ⟨j,hj,e⟩ := mem_positions.mp bad; exact out (mem_positions.mpr ⟨_,by omega,e⟩)
      have back := must_meet_other_end p.reverse maximal out' (by simpa using edge) (fun j hj hp he => interior _ (by omega) (by omega) (by omega))
      simpa using back
    · exact ⟨must_meet_other_end p maximal out edge interior,edge⟩
  refine ⟨x,p.addLast out true (by omega) (fun j hj => ?_)⟩; simp only [true_and]; constructor
  · intro adj; by_contra! h; exact interior j hj (by omega) (by omega) adj
  · rintro (end' | rfl)
    · simpa only [(by omega : j=m-1)] using both.2
    · exact both.1
end
section
variable {V : Type*} {G : SimpleGraph V}
def NoClaw (G : SimpleGraph V) : Prop := ∀ o u v w, u ≠ v → u ≠ w → v ≠ w → G.Adj o u → G.Adj o v → G.Adj o w → G.Adj u v ∨ G.Adj u w ∨ G.Adj v w
theorem noClaw_of_missing [Fintype V] (hg : G.Connected) (missing : ¬saving G 2) : NoClaw G := by
  intro o u v w uv uw vw ou ov ow; by_contra! bad; obtain ⟨a,b,d⟩ := bad; apply missing; apply claw_saving G hg (a:=o) {u,v,w} (by simp [uv,uw,vw])
  · intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> assumption
  · intro x hx y hy e; simp only [mem_insert,mem_singleton] at hx hy; rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact e.ne rfl | contradiction | exact a e.symm | exact b e.symm | exact d e.symm
theorem shiftIndex_lt {n k i} (hk : k<n) (hi : i<n) : shiftIndex n k i<n := by unfold shiftIndex; split <;> omega
theorem positions_turn {n k : ℕ} (hk : k<n) (f : ℕ → V) : positions (fun i => f (shiftIndex n k i)) n = positions f n := by
  ext x; simp only [mem_positions]; constructor
  · rintro ⟨i,hi,h⟩; exact ⟨_,shiftIndex_lt hk hi,h⟩
  · rintro ⟨i,hi,h⟩; let j := if k ≤ i then i-k else n-k+i; have lt : j<n := by dsimp [j]; split <;> omega
    have eq : shiftIndex n k j=i := (by unfold shiftIndex j; split_ifs <;> omega); exact ⟨j,lt,by simpa only [eq] using h⟩
theorem Layout.hasTwoNeighbors {n f} (p : Layout G n true f) (six : 5≤n) (claw : NoClaw G) {x : V} (out : x ∉ positions f n) (atZero : G.Adj x (f 0)) :
    G.Adj x (f 1) ∨ G.Adj x (f (n-1)) := by
  have diff (i : ℕ) (hi : i<n) : x ≠ f i := fun h => out (mem_positions.mpr ⟨i,hi,h.symm⟩)
  have endEdge := (p.edge 0 (by omega) (n-1) (by omega)).mpr (by simp [step]; omega); have other : f 1 ≠ f (n-1) := fun e => by have := p.inj 1 (by omega) (n-1) (by omega) e; omega
  have h := claw (f 0) x (f 1) (f (n-1)) (diff _ (by omega)) (diff _ (by omega)) other atZero.symm (p.consecutive (i:=0) (by omega)) endEdge
  rcases h with h | h | h
  · exact .inl h
  · exact .inr h
  · have step' := (p.edge 1 (by omega) (n-1) (by omega)).mp h; unfold step at step'; omega
theorem Layout.meetsMiddle {n f} (p : Layout G n true f) (six : 5≤n) (maximal : Longest G (n-1)) {x : V} (out : x ∉ positions f n) (contact : ∃ i < n, G.Adj (f i) x) :
    ∃ i < n, 0 < i ∧ i+1<n ∧ G.Adj (f i) x := by
  by_contra! none; obtain ⟨i,hi,e⟩ := contact; have first_or_last : i=0 ∨ i=n-1 := by grind (gen := 3) (splits := 5)
  have impossible {g : ℕ → V} (q : Layout G n true g) (outside : x ∉ positions g n) (edge : G.Adj (g (n-1)) x) (miss : ∀ j<n, 0 < j → j+1<n → ¬G.Adj (g j) x) : False := by
    have path := q.pathPart 1 (n-1) (by omega) (.inr (by omega)); have outside' : x ∉ positions (fun j => g (1+j)) (n-1) := by
      intro h; obtain ⟨j,hj,eq⟩ := mem_positions.mp h; exact outside (mem_positions.mpr ⟨_,by omega,eq⟩)
    have extension := path.addLast outside' false (by simp) (fun j hj => by grind (gen := 3) (splits := 5)); have := maximal _ _ extension; omega
  rcases first_or_last with rfl | rfl
  · have outside' : x ∉ positions (fun j => f (n-1-j)) n := by intro h; obtain ⟨j,hj,eq⟩ := mem_positions.mp h; exact out (mem_positions.mpr ⟨_,by omega,eq⟩)
    exact impossible p.reverse outside' (by simpa using e) (fun j hj hp he => none _ (by omega) (by omega) (by omega))
  · exact impossible p out e none
theorem Layout.twoNonadjacent {n f} (p : Layout G n true f) (six : 5≤n) (maximal : Longest G (n-1)) (claw : NoClaw G) {x : V}
    (out : x ∉ positions f n) (touch : ∃ i<n, G.Adj x (f i)) : ∃ a ∈ positions f n, ∃ b ∈ positions f n, a≠b ∧ ¬G.Adj a b ∧ G.Adj x a ∧ G.Adj x b := by
  obtain ⟨k,hk,ek⟩ := touch; let g := fun i => f (shiftIndex n k i); have q : Layout G n true g := p.turn hk; have setEq : positions g n = positions f n := positions_turn hk f
  have out' : x ∉ positions g n := setEq ▸ out; have zero : G.Adj x (g 0) := by simpa [g,shiftIndex,hk] using ek
  have go {h : ℕ → V} (layout : Layout G n true h) (eqSet : positions h n = positions f n) (e0 : G.Adj x (h 0)) (eL : G.Adj x (h (n-1))) :
      ∃ a ∈ positions f n, ∃ b ∈ positions f n, a≠b ∧ ¬G.Adj a b ∧ G.Adj x a ∧ G.Adj x b := by
    have hout : x ∉ positions h n := eqSet ▸ out; obtain ⟨j,hj,lo,up,ej⟩ := layout.meetsMiddle six maximal hout ⟨0,by omega,e0.symm⟩
    have idx (i : ℕ) (lt : i<n) : h i ∈ positions f n := eqSet ▸ mem_positions.mpr ⟨i,lt,rfl⟩
    have pair (i : ℕ) (lt : i<n) (diff : j ≠ i) (non : ¬step n true j i) (ei : G.Adj x (h i)) := And.intro (fun e : h j=h i => diff (layout.inj _ hj _ lt e))
        (And.intro (fun e => non ((layout.edge _ hj _ lt).mp e)) (And.intro ej.symm ei))
    by_cases h1 : j=1
    · exact ⟨_,idx j hj,_,idx (n-1) (by omega),pair _ (by omega) (by omega) (by unfold step; omega) eL⟩
    · exact ⟨_,idx j hj,_,idx 0 (by omega),pair _ (by omega) (by omega) (by unfold step; omega) e0⟩
  rcases q.hasTwoNeighbors six claw out' zero with next | prev
  · have turned := q.turn (k:=1) (by omega); exact go turned ((positions_turn (k:=1) (by omega) g).trans setEq) (by simpa [shiftIndex,show 1<n by omega] using next)
      (by simpa [shiftIndex,show n-1+1=n by omega] using zero)
  · exact go q setEq zero prev
theorem Layout.dominates [Fintype V] (hg : G.Connected) {n f} (p : Layout G n true f) (six : 5≤n) (maximal : Longest G (n-1)) (claw : NoClaw G) :
    ∀ y, covered G (positions f n) y := by
  intro y; by_contra no; have start : covered G (positions f n) (f 0) := .inl (mem_positions.mpr ⟨0,by omega,rfl⟩); obtain ⟨x,z,hx,hz,xz⟩ := crosses G hg start no
  have outside : x ∉ positions f n := fun h => hz (.inr ⟨_,h,xz⟩); obtain ⟨a,ha,ax⟩ := hx.resolve_left outside; obtain ⟨i,hi,rfl⟩ := mem_positions.mp ha
  obtain ⟨u,hu,v,hv,uv,miss,xu,xv⟩ := p.twoNonadjacent six maximal claw outside ⟨i,hi,ax.symm⟩; have zu : z ≠ u := fun e => hz (.inl (e ▸ hu))
  have zv : z ≠ v := fun e => hz (.inl (e ▸ hv)); rcases claw x z u v zu zv uv xz xu xv with h|h|h
  · exact hz (.inr ⟨u,hu,h.symm⟩)
  · exact hz (.inr ⟨v,hv,h.symm⟩)
  · exact miss h
end
section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
theorem Layout.trimmedCore (hg : G.Connected) {n f} (p : Layout G n true f) (six : 6≤n) (maximal : Longest G (n-1)) (claw : NoClaw G) : let K := positions (fun i => f (1+i)) (n-2)
    linked G K ∧ (∀ z, covered G K z) ∧ K.card=n-2 := by
  let K := positions (fun i => f (1+i)) (n-2); have q := p.pathPart 1 (n-2) (by omega) (.inr (by omega)); have inside (i : ℕ) (lo : 0 < i) (up : i+1<n) : f i ∈ K :=
    mem_positions.mpr ⟨i-1,by omega,congrArg f (by omega : 1+(i-1)=i)⟩
  refine ⟨q.prefixLinked (by omega) le_rfl,?_,q.count⟩; intro z; by_cases hz : z ∈ positions f n
  · obtain ⟨i,hi,rfl⟩ := mem_positions.mp hz; by_cases left : i=0
    · subst i; exact .inr ⟨_,inside 1 (by omega) (by omega),(p.consecutive (i:=0) (by omega)).symm⟩
    by_cases right : i=n-1
    · exact .inr ⟨_,inside (n-2) (by omega) (by omega), (by omega : n-2+1=i) ▸ p.consecutive (by omega)⟩
    exact .inl (inside _ (by omega) (by omega))
  obtain ⟨y,hy,edge⟩ := (p.dominates hg (by omega) maximal claw z).resolve_left hz; obtain ⟨i,hi,rfl⟩ := mem_positions.mp hy
  obtain ⟨j,_,lo,up,e⟩ := p.meetsMiddle (by omega) maximal hz ⟨_,hi,edge⟩; exact .inr ⟨_,inside j lo up,e⟩
theorem Layout.oddHole (hg : G.Connected) {n f} (p : Layout G n true f) (six : 6≤n) (maximal : Longest G (n-1)) (missing : ¬saving G 2) : n%2=1 := by
  by_contra no; obtain ⟨col,proper⟩ := p.bipartite (.inr (by omega)); obtain ⟨conn,dom,count⟩ := p.trimmedCore hg six maximal (noClaw_of_missing hg missing)
  exact missing ⟨_,_,⟨col,proper⟩,conn,dom,by rw [count,p.count]; omega⟩
omit [Fintype V] in
theorem Layout.coreLower {n f} (p : Layout G n true f) (six : 6≤n) (missing : ¬saving G 2) {K : Finset V} (conn : linked G K) (dom : ∀ z, covered G K z) : n-2 ≤ K.card := by
  have path := p.pathPart 0 (n-1) (by omega) (.inr (by omega)); obtain ⟨col,proper⟩ := path.bipartite (.inl rfl); by_contra no
  exact missing ⟨_,_,⟨col,proper⟩,conn,dom,by rw [path.count]; omega⟩
end
section
variable {V : Type*} {G : SimpleGraph V}
-- Contacts between an outside vertex and the cycle
def incident (n i j : ℕ) : Prop := j=i ∨ j=i+1 ∨ i+1=n ∧ j=0
structure Caps (G : SimpleGraph V) (n : ℕ) (f a : ℕ → V) : Prop where
  outside : ∀ i<n, a i ∉ positions f n
  contact : ∀ i<n, ∀ j<n, G.Adj (a i) (f j) ↔ incident n i j
private theorem end_distinguishes {n i j k : ℕ} (six : 6≤n) (_hi : i<n) (hj : j<n) (hk : k<n) (ij : i≠j) (disj : ¬step n true i j) (next : step n true j k) :
    ∃ t<n, incident n j t ∧ ¬incident n i t ∧ ¬incident n k t := by
  simp [step] at disj next; by_cases first : incident n k j
  · refine ⟨if j+1=n then 0 else j+1,?_,?_,?_,?_⟩ <;> unfold incident at * <;> split_ifs <;> simp_all <;> omega
  · exact ⟨j,hj,.inl rfl,by unfold incident; omega,first⟩
theorem Caps.injective {n f a} (h : Caps G n f a) (six : 6≤n) {i j : ℕ} (hi : i<n) (hj : j<n) (eq : a i=a j) : i=j := by
  have same (k : ℕ) (hk : k<n) : incident n i k ↔ incident n j k := by rw [← h.contact i hi k hk,← h.contact j hj k hk,eq]
  have x := (same i hi).mp (.inl rfl); have y := (same j hj).mpr (.inl rfl); unfold incident at x y; omega
theorem Caps.chordPropagates {n f a} (h : Caps G n f a) (six : 6≤n) (claw : NoClaw G) (sides : ∀ i<n, ∀ j<n, step n true i j → G.Adj (a i) (a j))
    {i j k : ℕ} (hi : i<n) (hj : j<n) (hk : k<n) (ij : i≠j) (ik : i≠k) (disj : ¬step n true i j) (next : step n true j k) (chord : G.Adj (a i) (a j)) : G.Adj (a i) (a k) := by
  obtain ⟨t,ht,tj,ti,tk⟩ := end_distinguishes six hi hj hk ij disj next; have exterior (s : ℕ) (hs : s<n) : a s ≠ f t := fun e => h.outside s hs (mem_positions.mpr ⟨t,ht,e.symm⟩)
  rcases claw (a j) (a i) (a k) (f t) (fun e => ik (h.injective six hi hk e)) (exterior i hi) (exterior k hk) chord.symm (sides j hj k hk next) ((h.contact j hj t ht).mpr tj)
    with yes|bad|bad
  · exact yes
  · exact (ti ((h.contact i hi t ht).mp bad)).elim
  · exact (tk ((h.contact k hk t ht).mp bad)).elim
theorem shiftIndex_step {n k i j : ℕ} (hk : k<n) (hi : i<n) (hj : j<n) : step n true (shiftIndex n k i) (shiftIndex n k j) ↔ step n true i j := by
  simp [step,shiftIndex]; split_ifs <;> omega
theorem shiftIndex_eq {n k i j : ℕ} (_hk : k<n) (hi : i<n) (hj : j<n) : shiftIndex n k i = shiftIndex n k j ↔ i=j := by unfold shiftIndex; split_ifs <;> omega
theorem shiftIndex_onto {n k : ℕ} (hk : k<n) {t : ℕ} (ht : t<n) : ∃ i<n, shiftIndex n k i=t := by
  refine ⟨if k ≤ t then t-k else n-k+t,?_,?_⟩
  · split <;> omega
  · unfold shiftIndex; split_ifs <;> omega
private theorem flood {P : ℕ → Prop} {n : ℕ} (six : 6≤n) (seed : ∃ j, 2≤j ∧ j+2≤n ∧ P j) (grow : ∀ j, 2≤j → j+2≤n → P j → P (j-1) ∧ P (j+1)) : ∀ k, 1≤k → k<n → P k := by
  classical
  let j := Nat.find seed; obtain ⟨lo,hi,start⟩ := Nat.find_spec seed; change 2≤j at lo; change j+2≤n at hi; change P j at start; have two : j=2 := by
    by_contra neg; have smaller := Nat.find_min seed (m:=j-1) (by change j-1<j; omega); exact smaller ⟨by omega,by omega,(grow j lo hi start).1⟩
  have start' : P 2 := two ▸ start; have forward (k : ℕ) (lo : 2≤k) (hi : k<n) : P k := by
    induction k,lo using Nat.le_induction with
    | base => exact start'
    | succ k lk ih => exact (grow k lk (by omega) (ih (by omega))).2
  intro k lk hk; by_cases small : k=1
  · subst k; exact (grow 2 (by omega) (by omega) start').1
  · exact forward k (by omega) hk
private theorem chord_universal {n : ℕ} (six : 6≤n) {A : ℕ → ℕ → Prop} (grow : ∀ i<n, ∀ j<n, ∀ k<n, i≠j → i≠k → ¬step n true i j →
      step n true j k → A i j → A i k) {i j : ℕ} (hi : i<n) (hj : j<n)
    (ne : i≠j) (far : ¬step n true i j) (edge : A i j) : ∀ k<n, k≠i → A i k := by
  let s := shiftIndex n i; have zero : s 0=i := (by simp [s,shiftIndex,hi]); have ss {u v : ℕ} (hu : u<n) (hv : v<n) : step n true (s u) (s v) ↔ step n true u v :=
    shiftIndex_step hi hu hv
  have eqs {u v : ℕ} (hu : u<n) (hv : v<n) : s u=s v ↔ u=v := shiftIndex_eq hi hu hv; have small (t : ℕ) (ht : t<n) : s t<n := shiftIndex_lt hi ht
  obtain ⟨u,hu,eu⟩ := shiftIndex_onto hi hj; change s u=j at eu; have far' : ¬step n true 0 u := fun h => far (by simpa only [zero,eu] using (ss (by omega) hu).mpr h)
  have u0 : u≠0 := fun h => ne (by rw [← eu,h,zero]); have seed : ∃ u, 2≤u ∧ u+2≤n ∧ A i (s u) := by simp [step] at far'; exact ⟨u,by omega,by omega,eu ▸ edge⟩
  have around (t : ℕ) (low : 2≤t) (up : t+2≤n) (adj : A i (s t)) {v : ℕ} (hv : v<n) (pos : 0 < v) (next : step n true t v) : A i (s v) := by
    have tlt : t<n := (by omega); have diff (u : ℕ) (hu : u<n) (pos : 0 < u) : i ≠ s u := by rw [←zero]; exact fun e => (by omega : 0≠u) ((eqs (by omega) hu).mp e)
    apply grow i hi (s t) (small t tlt) (s v) (small v hv) (diff t tlt (by omega)) (diff v hv pos)
    · rw [←zero]; intro e; have q := (ss (by omega) tlt).mp e; simp [step] at q; omega
    · exact (ss tlt hv).mpr next
    · exact adj
  have full := flood six seed (fun t lo up adj => ⟨around t lo up adj (by omega) (by omega) (by unfold step; omega), around t lo up adj (by omega) (by omega) (.inl rfl)⟩)
  intro k hk diff; obtain ⟨v,hv,ev⟩ := shiftIndex_onto hi hk; change s v=k at ev; have vp : v≠0 := fun e => diff (by rw [←ev,e,zero]); exact ev ▸ full v (by omega) hv
theorem Caps.clique {n f a} (h : Caps G n f a) (six : 6≤n) (claw : NoClaw G) (sides : ∀ i<n, ∀ j<n, step n true i j → G.Adj (a i) (a j))
    (remote : ∃ i<n, ∃ j<n, i≠j ∧ ¬step n true i j ∧ G.Adj (a i) (a j)) : ∀ i<n, ∀ j<n, i≠j → G.Adj (a i) (a j) := by
  obtain ⟨u,hu,v,hv,uv,far,e⟩ := remote; let A := fun i j => G.Adj (a i) (a j)
  have prop := @chord_universal n six A (fun i hi j hj k hk => h.chordPropagates six claw sides hi hj hk); have allU := prop hu hv uv far e; let w := shiftIndex n u 3
  have hw : w<n := shiftIndex_lt hu (by omega); have separated : u≠w ∧ ¬step n true u w := by dsimp [w,shiftIndex]; simp [step]; split_ifs <;> omega
  have allW := prop hw hu separated.1.symm (fun h => separated.2 (by unfold step at *; tauto)) (allU w hw separated.1.symm).symm
  intro i hi j hj ne; by_cases iu : i=u
  · subst i; exact allU j hj ne.symm
  by_cases iw : i=w
  · subst i; exact allW j hj ne.symm
  by_cases near : step n true i u
  · have farW : ¬step n true i w := by simp [step] at near; dsimp [w,shiftIndex]; simp [step]; split_ifs <;> omega
    exact prop hi hw iw farW (allW i hi iw).symm j hj ne.symm
  · exact prop hi hu iu near (allU i hi iu).symm j hj ne.symm
theorem Caps.dominates {n f a} (h : Caps G n f a) (p : Layout G n true f) (six : 6≤n) (claw : NoClaw G) (dom : ∀ z, covered G (positions f n) z) :
    ∀ z, covered G (positions a n) z := by
  intro z; by_contra miss; have amem (i : ℕ) (hi : i<n) : a i ∈ positions a n := mem_positions.mpr ⟨i,hi,rfl⟩
  have noA (i : ℕ) (hi : i<n) : ¬G.Adj z (a i) := fun e => miss (.inr ⟨_,amem i hi,e.symm⟩); have notC : z ∉ positions f n := by
    intro hz; obtain ⟨i,hi,rfl⟩ := mem_positions.mp hz; exact noA i hi ((h.contact i hi i hi).mpr (.inl rfl)).symm
  obtain ⟨v,hv,e⟩ := (dom z).resolve_left notC; obtain ⟨i,hi,rfl⟩ := mem_positions.mp hv; have prop (i j k : ℕ) (hi : i<n) (hj : j<n) (hk : k<n) (ei : G.Adj z (f i))
      (ij : step n true i j) (ki : incident n k i) (kj : ¬incident n k j) : G.Adj z (f j) := by
    have za : z≠a k := fun eq => miss (.inl (eq ▸ amem k hk)); have zf : z≠f j := fun eq => notC (mem_positions.mpr ⟨j,hj,eq.symm⟩)
    have af : a k≠f j := fun eq => h.outside k hk (mem_positions.mpr ⟨j,hj,eq.symm⟩); rcases claw (f i) z (a k) (f j) za zf af ei.symm ((h.contact k hk i hi).mpr ki).symm
      ((p.edge i hi j hj).mpr ij) with bad|yes|bad
    · exact (noA k hk bad).elim
    · exact yes
    · exact (kj ((h.contact k hk j hj).mp bad)).elim
  have descend (t : ℕ) (ht : t<n) (edge : G.Adj z (f t)) : G.Adj z (f 0) := by
    induction t with
    | zero => exact edge
    | succ t ih => exact ih (by omega) (prop (t+1) t (t+1) ht (by omega) ht edge (.inr (.inl rfl)) (.inl rfl) (by unfold incident; omega))
  have all (t : ℕ) (ht : t<n) : G.Adj z (f t) := by
    induction t with
    | zero => exact descend i hi e.symm
    | succ t ih =>
      let k := if t=0 then n-1 else t-1; exact prop t (t+1) k (by omega) ht (by dsimp [k]; split <;> omega) (ih (by omega)) (.inl rfl)
        (by unfold incident k; split_ifs <;> simp_all <;> omega) (by unfold incident k; split_ifs <;> simp_all <;> omega)
  have noPair {i j : ℕ} (hi : i<n) (hj : j<n) (diff : i≠j) (non : ¬step n true i j) : f i≠f j ∧ ¬G.Adj (f i) (f j) :=
    ⟨fun eq => diff (p.inj i hi j hj eq),fun adj => non ((p.edge i hi j hj).mp adj)⟩
  have h02 := noPair (i:=0) (j:=2) (by omega) (by omega) (by omega) (by simp [step]; omega)
  have h04 := noPair (i:=0) (j:=4) (by omega) (by omega) (by omega) (by simp [step]; omega); have h24 := noPair (i:=2) (j:=4) (by omega) (by omega) (by omega) (by simp [step])
  exact (claw z _ _ _ h02.1 h04.1 h24.1 (all 0 (by omega)) (all 2 (by omega)) (all 4 (by omega))).elim h02.2 (fun rest => rest.elim h04.2 h24.2)
theorem ecc_of_clique_core [Fintype V] (hg : G.Connected) {K : Finset V} (clique : ∀ x ∈ K, ∀ y ∈ K, x≠y → G.Adj x y) (dom : ∀ z, covered G K z)
    {x : V} (hx : x ∈ K) : ecc G x ≤ 2 := by
  have close (z : V) (hz : z ∈ K) : G.dist x z ≤ 1 := by
    by_cases eq : x=z
    · simp [eq]
    · exact le_of_eq (dist_eq_one_iff_adj.mpr (clique x hx z hz eq))
  apply Finset.sup_le; intro y _; rcases dom y with hy|⟨z,hz,e⟩
  · exact (close y hy).trans (by decide)
  · have tri : G.dist x y ≤ G.dist x z + G.dist z y := hg.dist_triangle; rw [dist_eq_one_iff_adj.mpr e] at tri; have bound := close z hz; omega
private def label (f a : ℕ → V) : ℕ ⊕ ℕ → V := Sum.elim f a
private def index : ℕ ⊕ ℕ → ℕ := Sum.elim id id
private def labelEdge (n : ℕ) (A : ℕ → ℕ → Prop) : ℕ ⊕ ℕ → ℕ ⊕ ℕ → Prop
  | .inl i, .inl j => step n true i j
  | .inl i, .inr j => incident n j i
  | .inr i, .inl j => incident n i j
  | .inr i, .inr j => A i j
private theorem capPath {n m f a} (p : Layout G n true f) (caps : Caps G n f a) (six : 6≤n) (A : ℕ → ℕ → Prop) (rel : ∀ i<n, ∀ j<n, G.Adj (a i) (a j) ↔ A i j)
    (g : ℕ → ℕ ⊕ ℕ) (valid : ∀ i<m, index (g i)<n) (inj : ∀ i<m, ∀ j<m, g i=g j → i=j) (edge : ∀ i<m, ∀ j<m, labelEdge n A (g i) (g j) ↔ step m false i j) :
    Layout G m false (fun i => label f a (g i)) := by
  have apart (i j : ℕ) (hi : i<n) (hj : j<n) : a i ≠ f j := fun e => caps.outside i hi (mem_positions.mpr ⟨j,hj,e.symm⟩)
  constructor
  · intro i hi j hj e; have gi := valid i hi; have gj := valid j hj; apply inj i hi j hj; cases ei : g i with
    | inl u =>
      cases ej : g j with
      | inl v => simp [ei,ej,index,label] at gi gj e; exact congrArg Sum.inl (p.inj u gi v gj e)
      | inr v => simp [ei,ej,index,label] at gi gj e; exact (apart v u gj gi e.symm).elim
    | inr u =>
      cases ej : g j with
      | inl v => simp [ei,ej,index,label] at gi gj e; exact (apart u v gi gj e).elim
      | inr v => simp [ei,ej,index,label] at gi gj e; exact congrArg Sum.inr (caps.injective six gi gj e)
  · intro i hi j hj; rw [← edge i hi j hj]; have gi := valid i hi; have gj := valid j hj; cases ei : g i <;> cases ej : g j <;> simp [ei,ej,index,label,labelEdge] at gi gj ⊢
    · exact p.edge _ gi _ gj
    · rw [G.adj_comm]; exact caps.contact _ gj _ gi
    · exact caps.contact _ gi _ gj
    · exact rel _ gi _ gj
theorem Caps.turn {n f a} (h : Caps G n f a) {k} (hk : k<n) : Caps G n (fun i => f (shiftIndex n k i)) (fun i => a (shiftIndex n k i)) := by
  constructor
  · intro i hi; rw [positions_turn hk]; exact h.outside _ (shiftIndex_lt hk hi)
  · intro i hi j hj; rw [h.contact _ (shiftIndex_lt hk hi) _ (shiftIndex_lt hk hj)]; unfold incident shiftIndex; split_ifs <;> omega
private def openLabels (n i : ℕ) : ℕ ⊕ ℕ := if i=0 then .inr 0 else if i=n then .inr 1 else .inl (if i=1 then 0 else n+1-i)
theorem Caps.firstEdge {n f a} (h : Caps G n f a) (p : Layout G n true f) (six : 6≤n) (maximal : Longest G n) : G.Adj (a 0) (a 1) := by
  by_contra miss; have back : ¬G.Adj (a 1) (a 0) := fun e => miss e.symm; have made := capPath (m:=n+1) p h six (fun i j => G.Adj (a i) (a j)) (fun _ _ _ _ => Iff.rfl)
    (openLabels n) (by
      intro i hi; unfold openLabels; split_ifs <;> simp [index] <;> omega)
    (by
      intro i hi j hj eq; unfold openLabels at eq; split_ifs at eq <;> simp_all <;> omega)
    (by
      intro i hi j hj; unfold openLabels; split_ifs <;> simp [labelEdge,step,incident,miss,back] <;> omega)
  have := maximal _ _ made; omega
theorem Caps.sides {n f a} (h : Caps G n f a) (p : Layout G n true f) (six : 6≤n) (maximal : Longest G n) : ∀ i<n, ∀ j<n, step n true i j → G.Adj (a i) (a j) := by
  have next (i : ℕ) (hi : i<n) : G.Adj (a i) (a (if i+1=n then 0 else i+1)) := by
    have e := (h.turn hi).firstEdge (p.turn hi) six maximal; have e0 : shiftIndex n i 0=i := (by simp [shiftIndex,hi]); have e1 : shiftIndex n i 1=(if i+1=n then 0 else i+1) := by
      unfold shiftIndex; split_ifs <;> omega
    simpa only [e0,e1] using e
  intro i hi j hj s; have either : j=(if i+1=n then 0 else i+1) ∨ i=(if j+1=n then 0 else j+1) := by simp [step] at s; split_ifs <;> omega
  rcases either with e|e
  · rw [e]; exact next i hi
  · rw [e]; exact (next j hj).symm
private def doubleLabels (i : ℕ) : ℕ ⊕ ℕ := if i=0 then .inr 0 else if i=3 then .inr 2 else if i=4 then .inr 3 else .inl (if i≤2 then i else i-1)
theorem Caps.remote {n f a} (h : Caps G n f a) (p : Layout G n true f) (six : 6≤n) (maximal : Longest G n) : ∃ i<n, ∃ j<n, i≠j ∧ ¬step n true i j ∧ G.Adj (a i) (a j) := by
  by_contra! no; have rel (i : ℕ) (hi : i<n) (j : ℕ) (hj : j<n) : G.Adj (a i) (a j) ↔ step n true i j := by
    refine ⟨fun e => ?_,h.sides p six maximal i hi j hj⟩; by_contra miss; exact no i hi j hj (fun eq => e.ne (congrArg a eq)) miss e
  have made := capPath (m:=n+1) p h six (step n true) rel doubleLabels (by
      intro i hi; unfold doubleLabels; split_ifs <;> simp [index] <;> omega)
    (by
      intro i hi j hj eq; unfold doubleLabels at eq; split_ifs at eq <;> simp_all <;> omega)
    (by
      intro i hi j hj; unfold doubleLabels; split_ifs <;> simp [labelEdge,step,incident] <;> omega)
  have := maximal _ _ made; omega
def oneLabel (f : ℕ → V) (x : V) : Option ℕ → V
  | none => x
  | some i => f i
def oneEdge (n : ℕ) (H : ℕ → Prop) : Option ℕ → Option ℕ → Prop
  | none, none => False
  | some i, none => H i
  | none, some j => H j
  | some i, some j => step n true i j
theorem Layout.splice {n f} (p : Layout G n true f) {x : V} (out : x ∉ positions f n) (H : ℕ → Prop) (contacts : ∀ i<n, G.Adj x (f i) ↔ H i)
    (m : ℕ) (c : Bool) (g : ℕ → Option ℕ) (valid : ∀ i<m, ∀ j, g i=some j → j<n) (inj : ∀ i<m, ∀ j<m, g i=g j → i=j)
    (edges : ∀ i<m, ∀ j<m, oneEdge n H (g i) (g j) ↔ step m c i j) : Layout G m c (fun i => oneLabel f x (g i)) := by
  have fresh (i : ℕ) (hi : i<n) : x≠f i := fun e => out (mem_positions.mpr ⟨i,hi,e.symm⟩); constructor
  · intro i hi j hj e; apply inj i hi j hj; cases ei : g i <;> cases ej : g j <;> simp [ei,ej,oneLabel] at e ⊢
    · exact (fresh _ (valid j hj _ ej) e).elim
    · exact (fresh _ (valid i hi _ ei) e.symm).elim
    · exact p.inj _ (valid i hi _ ei) _ (valid j hj _ ej) e
  · intro i hi j hj; rw [←edges i hi j hj]; cases ei : g i <;> cases ej : g j <;> simp [oneLabel,oneEdge]
    · exact contacts _ (valid j hj _ ej)
    · rw [G.adj_comm]; exact contacts _ (valid i hi _ ei)
    · exact p.edge _ (valid i hi _ ei) _ (valid j hj _ ej)
private def shortLabels (i : ℕ) : Option ℕ := if i=1 then none else some (if i=0 then 0 else i+1)
private theorem capEnds {m g} (q : Layout G m true g) (six : 6≤m) (claw : NoClaw G) (dom : ∀ z, covered G (positions g m) z)
    (lower : ∀ K, linked G K → (∀ z, covered G K z) → m-1≤K.card) : ∃ z, z ∉ positions g m ∧ ∀ i<m, G.Adj z (g i) ↔ i=0 ∨ i+1=m := by
  let K := positions (fun i => g (1+i)) (m-2); have inner := q.pathPart 1 (m-2) (by omega) (.inr (by omega)); have conn : linked G K := inner.prefixLinked (by omega) le_rfl
  have size : K.card=m-2 := inner.count; have miss : ¬∀ z, covered G K z := (by intro h; have := lower K conn h; omega); obtain ⟨z,no⟩ := not_forall.mp miss
  have inside (i : ℕ) (lo : 0 < i) (up : i+1<m) : g i ∈ K := mem_positions.mpr ⟨i-1,by omega,congrArg g (by omega : 1+(i-1)=i)⟩
  have notTouch (i : ℕ) (lo : 0 < i) (up : i+1<m) : ¬G.Adj z (g i) := fun e => no (.inr ⟨_,inside i lo up,e.symm⟩)
  have out : z ∉ positions g m := by
    intro h; obtain ⟨i,hi,rfl⟩ := mem_positions.mp h; by_cases first : i=0
    · subst i; exact no (.inr ⟨_,inside 1 (by omega) (by omega),(q.consecutive (i:=0) (by omega)).symm⟩)
    by_cases last : i=m-1
    · exact no (.inr ⟨_,inside (m-2) (by omega) (by omega), (by omega : m-2+1=i) ▸ q.consecutive (by omega)⟩)
    exact no (.inl (inside _ (by omega) (by omega)))
  obtain ⟨v,hv,vz⟩ := (dom z).resolve_left out; obtain ⟨i,hi,rfl⟩ := mem_positions.mp hv; have where' : i=0 ∨ i=m-1 := by
    by_contra! h; exact notTouch i (by omega) (by omega) vz.symm
  have both : G.Adj z (g 0) ∧ G.Adj z (g (m-1)) := by
    rcases where' with rfl|rfl
    · exact ⟨vz.symm,(q.hasTwoNeighbors (by omega) claw out vz.symm).resolve_left (notTouch 1 (by omega) (by omega))⟩
    · let k := m-1; have hk : k<m := (by dsimp [k]; omega); have hk0 : shiftIndex m k 0=m-1 := by simp [shiftIndex,k,show m-1<m by omega]
      have hk1 : shiftIndex m k 1=0 := (by unfold shiftIndex k; split <;> omega); have hkL : shiftIndex m k (m-1)=m-2 := by unfold shiftIndex k; split <;> omega
      have out' : z ∉ positions (fun j => g (shiftIndex m k j)) m := by rwa [positions_turn hk]
      have either := (q.turn hk).hasTwoNeighbors (by omega) claw out' (by simpa only [hk0] using vz.symm); simp only [hk1,hkL] at either
      exact ⟨either.resolve_right (notTouch _ (by omega) (by omega)),vz.symm⟩
  refine ⟨z,out,fun i hi => ⟨fun e => ?_,?_⟩⟩
  · by_contra! h; exact notTouch i (by omega) (by omega) e
  · rintro (rfl|eq)
    · exact both.1
    · simpa only [(by omega : i=m-1)] using both.2
theorem caps_exist {m g} (q : Layout G m true g) (six : 6≤m) (claw : NoClaw G) (dom : ∀ z, covered G (positions g m) z)
    (lower : ∀ K, linked G K → (∀ z, covered G K z) → m-1≤K.card) : ∃ a, Caps G m g a := by
  have each (i : ℕ) (hi : i<m) : ∃ z, z ∉ positions g m ∧ ∀ j<m, G.Adj z (g j) ↔ incident m i j := by
    let k := if i+1=m then 0 else i+1; have hk : k<m := (by dsimp [k]; split <;> omega); have eq := positions_turn hk g
    obtain ⟨z,out,contacts⟩ := capEnds (q.turn hk) six claw (fun z => eq ▸ dom z) lower; refine ⟨z,eq ▸ out,fun j hj => ?_⟩; obtain ⟨u,hu,eu⟩ := shiftIndex_onto hk hj
    have h := contacts u hu; rw [eu] at h; rw [h,← eu]; unfold incident shiftIndex k; split_ifs <;> omega
  let a := fun i => if hi : i<m then (each i hi).choose else g 0; exact ⟨a,fun i hi => by simpa [a,hi] using (each i hi).choose_spec.1,
    fun i hi j hj => by simpa [a,hi] using (each i hi).choose_spec.2 j hj⟩
-- Excluding four contacts
theorem no_four_contacts [Fintype V] (hg : G.Connected) (radiusThree : ∀ v, 3≤ecc G v) {n f} (p : Layout G n true f) (seven : 7≤n) (maximal : Longest G (n-1))
    (missing : ¬saving G 2) {x : V} (out : x ∉ positions f n) (contacts : ∀ j<n, G.Adj x (f j) ↔ j<4) : False := by
  let m := n-1; let g := fun i => oneLabel f x (shortLabels i); have q : Layout G m true g := p.splice out (· < 4) contacts m true shortLabels
    (by intro i hi j e; unfold shortLabels at e; dsimp [m] at hi; split_ifs at e <;> simp_all <;> omega)
    (by intro i hi j hj e; unfold shortLabels at e; dsimp [m] at hi hj; split_ifs at e <;> simp_all)
    (by intro i hi j hj; unfold shortLabels m at *; split_ifs <;> simp [oneEdge,step] <;> omega)
  have claw := noClaw_of_missing hg missing; have kept (j : ℕ) (hj : j<n) (one : j≠1) (two : j≠2) : f j ∈ positions g m := by
    refine mem_positions.mpr ⟨if j=0 then 0 else j-1,?_,?_⟩
    · dsimp [m]; split <;> omega
    · dsimp [g,shortLabels]; split_ifs <;> simp_all [oneLabel] <;> congr 1 <;> omega
  have member : x ∈ positions g m := mem_positions.mpr ⟨1,by dsimp [m]; omega,by simp [g,shortLabels,oneLabel]⟩; have dom (z : V) : covered G (positions g m) z := by
    by_cases hz : z ∈ positions f n
    · obtain ⟨j,hj,rfl⟩ := mem_positions.mp hz; by_cases e : j=1 ∨ j=2
      · exact .inr ⟨x,member,(contacts _ hj).mpr (by omega)⟩
      · exact .inl (kept j hj (by tauto) (by tauto))
    obtain ⟨u,hu,uz⟩ := (p.dominates hg (by omega) maximal claw z).resolve_left hz; obtain ⟨i,hi,rfl⟩ := mem_positions.mp hu
    obtain ⟨v,hv,w,hw,diff,non,zv,zw⟩ := p.twoNonadjacent (by omega) maximal claw hz ⟨i,hi,uz.symm⟩; obtain ⟨j,hj,rfl⟩ := mem_positions.mp hv
    obtain ⟨k,hk,rfl⟩ := mem_positions.mp hw; by_cases first : j≠1 ∧ j≠2
    · exact .inr ⟨_,kept _ hj first.1 first.2,zv.symm⟩
    have second : k≠1 ∧ k≠2 := by by_contra! neg; have ne : j≠k := fun e => diff (congrArg f e); exact non ((p.edge _ hj _ hk).mpr (by unfold step; omega))
    exact .inr ⟨_,kept _ hk second.1 second.2,zw.symm⟩
  have six : 6≤m := (by dsimp [m]; omega); obtain ⟨a,cap⟩ := caps_exist q six claw dom (fun K conn hd => by have lower := p.coreLower (by omega) missing conn hd; dsimp [m]; omega)
  have cc := cap.clique six claw (cap.sides q six maximal) (cap.remote q six maximal); have clique : ∀ u ∈ positions a m, ∀ v ∈ positions a m, u≠v → G.Adj u v := by
    intro u hu v hv ne; obtain ⟨i,hi,rfl⟩ := mem_positions.mp hu; obtain ⟨j,hj,rfl⟩ := mem_positions.mp hv; exact cc i hi j hj (fun eq => ne (congrArg a eq))
  have upper := ecc_of_clique_core hg clique (cap.dominates q six claw dom) (mem_positions.mpr ⟨0,by omega,rfl⟩ : a 0 ∈ positions a m)
  have lb := radiusThree (a 0); omega
def successor (n i : ℕ) := if i+1=n then 0 else i+1
def predecessor (n i : ℕ) := if i=0 then n-1 else i-1
theorem Layout.noIsolated {n f} (p : Layout G n true f) (six : 5≤n) (claw : NoClaw G) {x : V} (out : x ∉ positions f n) {i : ℕ} (hi : i<n) (hit : G.Adj x (f i)) :
    G.Adj x (f (successor n i)) ∨ G.Adj x (f (predecessor n i)) := by
  have out' : x ∉ positions (fun j => f (shiftIndex n i j)) n := (by rwa [positions_turn hi]); have e0 : shiftIndex n i 0=i := by simp [shiftIndex,hi]
  have e1 : shiftIndex n i 1=successor n i := by unfold shiftIndex successor; split_ifs <;> omega
  have eL : shiftIndex n i (n-1)=predecessor n i := by unfold shiftIndex predecessor; split_ifs <;> omega
  have h := (p.turn hi).hasTwoNeighbors six claw out' (by simpa only [e0] using hit); simpa only [e1,eL] using h
theorem Layout.threeContacts {n f} (p : Layout G n true f) (six : 5≤n) (maximal : Longest G (n-1)) (claw : NoClaw G) {x : V} (out : x ∉ positions f n)
    (touch : ∃ i<n, G.Adj x (f i)) : ∃ i<n, ∃ j<n, ∃ k<n, i≠j ∧ i≠k ∧ j≠k ∧ G.Adj x (f i) ∧ G.Adj x (f j) ∧ G.Adj x (f k) := by
  obtain ⟨u,hu,v,hv,diff,non,xu,xv⟩ := p.twoNonadjacent six maximal claw out touch; obtain ⟨i,hi,rfl⟩ := mem_positions.mp hu; obtain ⟨j,hj,rfl⟩ := mem_positions.mp hv
  have choose (k : ℕ) (hk : k<n) (ep : step n true i k) (xk : G.Adj x (f k)) := let edge := (p.edge i hi k hk).mpr ep
    And.intro (fun e : i=k => edge.ne (congrArg f e)) (And.intro (fun e : j=k => non (e ▸ edge)) xk)
  refine ⟨i,hi,j,hj,?_⟩; have ij : i≠j := fun e => diff (congrArg f e); rcases p.noIsolated six claw out hi xu with h|h
  · have k := choose (successor n i) (by unfold successor; split <;> omega) (by unfold successor; split <;> simp [step]; omega) h
    exact ⟨_,by unfold successor; split <;> omega,ij,k.1,k.2.1,xu,xv,k.2.2⟩
  · have k := choose (predecessor n i) (by unfold predecessor; split <;> omega) (by unfold predecessor; split <;> simp [step] <;> omega) h
    exact ⟨_,by unfold predecessor; split <;> omega,ij,k.1,k.2.1,xu,xv,k.2.2⟩
theorem Layout.noIndependentContacts {n f} (p : Layout G n true f) (claw : NoClaw G) {x : V} {i j k : ℕ} (hi : i<n) (hj : j<n) (hk : k<n)
    (ij : i≠j ∧ ¬step n true i j) (ik : i≠k ∧ ¬step n true i k) (jk : j≠k ∧ ¬step n true j k) (xi : G.Adj x (f i)) (xj : G.Adj x (f j)) (xk : G.Adj x (f k)) : False := by
  have pair {a b : ℕ} (ha : a<n) (hb : b<n) (h : a≠b ∧ ¬step n true a b) : f a≠f b ∧ ¬G.Adj (f a) (f b) := ⟨fun e => h.1 (p.inj _ ha _ hb e),fun e => h.2 ((p.edge _ ha _ hb).mp e)⟩
  have u := pair hi hj ij; have v := pair hi hk ik; have w := pair hj hk jk; exact (claw x _ _ _ u.1 v.1 w.1 xi xj xk).elim u.2 (fun h => h.elim v.2 w.2)
theorem contact_start {n : ℕ} (P : ℕ → Prop) (hit : ∃ i<n, P i) (blank : ∃ i<n, ¬P i) : ∃ i<n, P i ∧ ¬P (predecessor n i) := by
  by_contra! closed; have descend {i j : ℕ} (hi : i<n) (hj : j ≤ i) (pi : P i) : P j := by
    induction i with
    | zero => have eq : j=0 := (by omega); exact eq ▸ pi
    | succ i ih =>
      by_cases e : j=i+1
      · exact e ▸ pi
      · have next := closed (i+1) hi pi; exact ih (by omega) (by omega) (by simpa [predecessor] using next)
  obtain ⟨i,hi,pi⟩ := hit; obtain ⟨j,hj,pj⟩ := blank; have zero := descend hi (Nat.zero_le _) pi; have last := closed 0 (by omega) zero
  exact pj (descend (i:=n-1) (by omega) (by omega) (by simpa [predecessor] using last))
-- Excluding two separated pairs
theorem no_two_pairs [Fintype V] (hg : G.Connected) (radiusThree : ∀ v, 3≤ecc G v) {n f} (p : Layout G n true f) (seven : 7≤n) (maximal : Longest G (n-1))
    (missing : ¬saving G 2) {x : V} (out : x ∉ positions f n) {j : ℕ} (lo : 3≤j) (hi : j+2<n) (contacts : ∀ t<n, G.Adj x (f t) ↔ t=0 ∨ t=1 ∨ t=j ∨ t=j+1) : False := by
  let K := positions (fun i => f (3+i)) (n-4); have inner := p.pathPart 3 (n-4) (by omega) (.inr (by omega)); have kept (i : ℕ) (low : 3 ≤ i) (up : i+1<n) : f i ∈ K :=
    mem_positions.mpr ⟨i-3,by omega,congrArg f (by omega : 3+(i-3)=i)⟩
  have xj := (contacts j (by omega)).mpr (by tauto); have conn := linked_insert G (K:=K) (inner.prefixLinked (by omega) le_rfl)
    (show covered G K x from .inr ⟨_,kept j lo (by omega),xj.symm⟩)
  have claw := noClaw_of_missing hg missing; have dom (z : V) : covered G (insert x K) z := by
    by_contra no; have zx : z≠x := fun e => no (.inl (mem_insert.mpr (.inl e))); have zmiss : ¬G.Adj z x := fun e => no (.inr ⟨x,mem_insert_self _ _,e.symm⟩)
    have outz : z ∉ positions f n := by
      intro h; obtain ⟨i,ii,rfl⟩ := mem_positions.mp h; by_cases left : i=0 ∨ i=1
      · exact zmiss ((contacts _ ii).mpr (by omega)).symm
      by_cases isTwo : i=2
      · subst i; exact no (.inr ⟨f 3,mem_insert_of_mem (kept 3 (by omega) (by omega)), (p.consecutive (i:=2) (by omega)).symm⟩)
      by_cases last : i+1=n
      · have eq : n-2+1=i := (by omega); exact no (.inr ⟨_,mem_insert_of_mem (kept (n-2) (by omega) (by omega)),eq ▸ p.consecutive (by omega)⟩)
      exact no (.inl (mem_insert_of_mem (kept i (by omega) (by omega))))
    have confined (i : ℕ) (ii : i<n) (edge : G.Adj z (f i)) : i≤2 ∨ i=n-1 := by by_contra! h; exact no (.inr ⟨_,mem_insert_of_mem (kept i (by omega) (by omega)),edge.symm⟩)
    obtain ⟨v,hv,vz⟩ := (p.dominates hg (by omega) maximal claw z).resolve_left outz; obtain ⟨i,ii,rfl⟩ := mem_positions.mp hv; obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw,eu,ev,ew⟩ :=
      p.threeContacts (by omega) maximal claw outz ⟨i,ii,vz.symm⟩
    have cu := confined u hu eu; have cv := confined v hv ev; have cw := confined w hw ew; have allThree (a b : ℕ) (ha : ¬G.Adj z (f a)) (hb : ¬G.Adj z (f b)) :
        u≠a ∧ v≠a ∧ w≠a ∧ u≠b ∧ v≠b ∧ w≠b := by grind (gen := 3) (splits := 5)
    have e0 : G.Adj z (f 0) := by
      by_contra neg; have last : ¬G.Adj z (f (n-1)) := by
        intro e; have r := p.noIsolated (by omega) claw outz (by omega : n-1<n) e; have h0 : successor n (n-1)=0 := by unfold successor; split <;> omega
        have hl : predecessor n (n-1)=n-2 := (by unfold predecessor; split <;> omega); rw [h0,hl] at r; have which := confined _ (by omega) (r.resolve_left neg); omega
      have forb := allThree _ _ neg last; omega
    have e1 : G.Adj z (f 1) := by
      by_contra neg; have two : ¬G.Adj z (f 2) := by
        intro e; have r := p.noIsolated (by omega) claw outz (by omega : 2<n) e; have h3 : successor n 2=3 := by unfold successor; split <;> omega
        rw [h3,show predecessor n 2=1 by rfl] at r; have which := confined _ (by omega) (r.resolve_right neg); omega
      have forb := allThree _ _ neg two; omega
    have flank (a b : ℕ) (ha : a<n) (hb : b<n) (za : G.Adj z (f a)) (xa : G.Adj x (f a)) (ab : step n true a b) (xb : ¬G.Adj x (f b)) : G.Adj z (f b) := by
      have zb : z≠f b := fun e => outz (mem_positions.mpr ⟨_,hb,e.symm⟩); have xfb : x≠f b := fun e => out (mem_positions.mpr ⟨_,hb,e.symm⟩)
      exact ((claw (f a) z x (f b) zx zb xfb za.symm xa.symm ((p.edge _ ha _ hb).mpr ab)).resolve_left zmiss).resolve_right xb
    have eL := flank 0 (n-1) (by omega) (by omega) e0 ((contacts _ (by omega)).mpr (by omega)) (by simp [step]; omega) (fun e => by have := (contacts _ (by omega)).mp e; omega)
    have e2 := flank 1 2 (by omega) (by omega) e1 ((contacts _ (by omega)).mpr (by omega)) (.inl rfl) (fun e => by have := (contacts _ (by omega)).mp e; omega)
    let k := n-1; have hk : k<n := (by dsimp [k]; omega); apply no_four_contacts hg radiusThree (p.turn hk) seven maximal missing (x:=z) (by rwa [positions_turn hk])
    intro t ht; have below := shiftIndex_lt hk ht; constructor
    · intro e; have inside := confined _ below e; unfold shiftIndex k at inside; split_ifs at inside <;> omega
    · intro small; have labels : shiftIndex n k t=n-1 ∨ shiftIndex n k t=0 ∨ shiftIndex n k t=1 ∨ shiftIndex n k t=2 := by unfold shiftIndex k; split_ifs <;> omega
      rcases labels with cut|cut|cut|cut <;> simpa only [cut] using (by first | exact eL | exact e0 | exact e1 | exact e2)
  have lower := p.coreLower (by omega) missing conn dom; have up := card_insert_le x K; have size : K.card=n-4 := inner.count; omega
end
section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
def TripleContact (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (x : V) := ∃ k<n, ∀ i<n, G.Adj x (f i) ↔ i=k ∨ step n true i k
private theorem normalized_triple (hg : G.Connected) (radiusThree : ∀ v, 3≤ecc G v) {n f} (p : Layout G n true f) (seven : 7≤n) (maximal : Longest G (n-1))
    (missing : ¬saving G 2) {x : V} (out : x ∉ positions f n) (zero : G.Adj x (f 0)) (last : ¬G.Adj x (f (n-1))) : ∀ i<n, G.Adj x (f i) ↔ i<3 := by
  let hit := fun i => G.Adj x (f i); have claw := noClaw_of_missing hg missing; have one := (p.hasTwoNeighbors (by omega) claw out zero).resolve_right last
  have tail {j k : ℕ} (jp : 2≤j) (separated : j+2≤k) (kl : k+1<n) (ej : hit j) : ¬hit k :=
    fun ek => p.noIndependentContacts claw (i:=0) (j:=j) (k:=k) (by omega) (by omega) (by omega) (by simp [step]; omega) (by simp [step]; omega) (by simp [step]; omega) zero ej ek
  by_cases two : hit 2
  · have cap (k : ℕ) (hk : k<n) (ek : hit k) : k<4 := (by grind (gen := 3) (splits := 5)); have three : ¬hit 3 := by
      intro e3; apply no_four_contacts hg radiusThree p seven maximal missing out; intro k hk; refine ⟨cap k hk,fun h => ?_⟩; have val : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
      rcases val with rfl|rfl|rfl|rfl <;> assumption
    intro k hk; constructor
    · intro ek; have h := cap k hk ek; have ne : k≠3 := fun e => three (e ▸ ek); omega
    · intro small; have val : k=0 ∨ k=1 ∨ k=2 := (by omega); rcases val with rfl|rfl|rfl <;> assumption
  · obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw,eu,ev,ew⟩ := p.threeContacts (by omega) maximal claw out ⟨0,by omega,zero⟩
    have seed : ∃ j, 3≤j ∧ j<n ∧ hit j := (by grind (gen := 3) (splits := 5)); let j := Nat.find seed; have hj : 3≤j ∧ j<n ∧ hit j := Nat.find_spec seed
    have minimal (t : ℕ) (lt : t<j) (lb : 3≤t) (ht : t<n) : ¬hit t := fun e => Nat.find_min seed lt ⟨lb,ht,e⟩
    have previous : ¬hit (j-1) := (by grind (gen := 3) (splits := 5)); have jl : j+1<n := by have ne : j≠n-1 := fun eq => last (eq ▸ hj.2.2); omega
    have ej1 : hit (j+1) := by have eq := p.noIsolated (by omega) claw out hj.2.1 hj.2.2; simpa [successor,predecessor,show j+1≠n by omega,show j≠0 by omega,previous,hit] using eq
    have room : j+2<n := (by grind (gen := 3) (splits := 5)); exfalso; apply no_two_pairs hg radiusThree p seven maximal missing out hj.1 room; intro k hk; constructor
    · intro ek; by_contra! neg; have notLast : k≠n-1 := fun e => last (e ▸ ek); by_cases before : k<j
      · have ne : k≠2 := fun e => two (e ▸ ek); exact minimal k before (by omega) hk ek
      · exact tail (j:=j) (by omega) (by omega) (by omega) hj.2.2 ek
    · rintro (rfl|rfl|rfl|rfl) <;> first | exact zero | exact one | exact hj.2.2 | exact ej1
theorem all_triples (hg : G.Connected) (radiusThree : ∀ v, 3≤ecc G v) {n f} (p : Layout G n true f) (seven : 7≤n) (maximal : Longest G (n-1)) (missing : ¬saving G 2) {x : V}
    (out : x ∉ positions f n) : TripleContact G n f x := by
  let hit := fun i => G.Adj x (f i); have claw := noClaw_of_missing hg missing; obtain ⟨y,hy,yx⟩ := (p.dominates hg (by omega) maximal claw x).resolve_left out
  obtain ⟨j,hj,rfl⟩ := mem_positions.mp hy; have blank : ∃ i<n, ¬hit i := by
    by_contra! all; exact p.noIndependentContacts claw (i:=0) (j:=2) (k:=4) (by omega) (by omega) (by omega) (by simp [step]; omega) (by simp [step]; omega) (by simp [step])
      (all 0 (by omega)) (all 2 (by omega)) (all 4 (by omega))
  obtain ⟨k,hk,ek,miss⟩ := contact_start hit ⟨j,hj,yx.symm⟩ blank; let s := shiftIndex n k; have zero : s 0=k := by simp [s,shiftIndex,hk]
  have last : s (n-1)=predecessor n k := (by unfold s shiftIndex predecessor; split_ifs <;> omega); have turn := normalized_triple hg radiusThree (p.turn hk) seven maximal missing
    (x:=x) (by rwa [positions_turn hk]) (by change G.Adj x (f (s 0)); rw [zero]; exact ek) (by change ¬G.Adj x (f (s (n-1))); rw [last]; exact miss)
  refine ⟨s 1,shiftIndex_lt hk (by omega),fun i hi => ?_⟩; obtain ⟨u,hu,eq⟩ := shiftIndex_onto hk hi
  rw [← eq,turn u hu,shiftIndex_eq hk hu (by omega),shiftIndex_step hk hu (by omega)]; simp [step]; omega
end
section
variable {V : Type*} {G : SimpleGraph V}
def contactIndices (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (z : V) := (range n).filter fun i => G.Adj z (f i)
theorem TripleContact.count {n f z} (h : TripleContact G n f z) (seven : 7≤n) : (contactIndices G n f z).card=3 := by
  obtain ⟨k,hk,hits⟩ := h; let u := predecessor n k; let v := successor n k; have eq : contactIndices G n f z={k,u,v} := by
    ext i; simp only [contactIndices,mem_filter,mem_range,mem_insert,mem_singleton]; by_cases hi : i<n
    · rw [hits i hi]; unfold u v predecessor successor; simp [step,hi]; split_ifs <;> omega
    · unfold u v predecessor successor; split_ifs <;> omega
  have distinct : k≠u ∧ k≠v ∧ u≠v := by unfold u v predecessor successor; split_ifs <;> omega
  rw [eq]; simp [distinct.1,distinct.2.1,distinct.2.2]
-- From consecutive triples to clique classes
def near (G : SimpleGraph V) (x y : V) := x=y ∨ G.Adj x y
theorem near_comm (x y : V) : near G x y ↔ near G y x := or_congr eq_comm (G.adj_comm x y)
private theorem replaced {n f} (p : Layout G n true f) {x : V} (out : x ∉ positions f n) {k : ℕ} (hk : k<n) (hit : ∀ i<n, G.Adj x (f i) ↔ i=k ∨ step n true i k) :
    Layout G n true (fun i => if i=k then x else f i) := by
  have diff (i : ℕ) (hi : i<n) : f i ≠ x := fun e => out (mem_positions.mpr ⟨i,hi,e⟩); constructor
  · intro i hi j hj e; split_ifs at e with u v v
    · omega
    · exact (diff j hj e.symm).elim
    · exact (diff i hi e).elim
    · exact p.inj _ hi _ hj e
  · intro i hi j hj; by_cases ei : i=k <;> by_cases ej : j=k
    · subst i; subst j; simpa using (p.edge k hk k hk)
    · subst i; simp only [ite_true,ej,ite_false]; rw [hit _ hj]; simp [ej,step]; tauto
    · subst j; simp only [ite_true,ei,ite_false]; rw [G.adj_comm,hit _ hi]; simp [ei]
    · simp only [ei,ej,ite_false]; exact p.edge _ hi _ hj
structure CycleClasses (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (index : V → ℕ) : Prop where
  bound : ∀ x, index x<n
  sectionIndex : ∀ i<n, index (f i)=i
  relation : ∀ x y, near G x y ↔ index x=index y ∨ step n true (index x) (index y)
theorem cycle_classes [Fintype V] (hg : G.Connected) (radiusThree : ∀ v, 3≤ecc G v) {n f} (p : Layout G n true f) (seven : 7≤n) (maximal : Longest G (n-1))
    (missing : ¬saving G 2) : ∃ index, CycleClasses G n f index := by
  have assign (x : V) : ∃ k<n, (x ∈ positions f n → x=f k) ∧ ∀ z, near G z x ↔ near G z (f k) := by
    by_cases base : x ∈ positions f n
    · obtain ⟨k,hk,rfl⟩ := mem_positions.mp base; exact ⟨k,hk,fun _ => rfl,fun _ => Iff.rfl⟩
    obtain ⟨k,hk,hit⟩ := all_triples hg radiusThree p seven maximal missing base; let g := fun i => if i=k then x else f i; have q : Layout G n true g := replaced p base hk hit
    have xk := (hit k hk).mpr (.inl rfl); refine ⟨k,hk,fun bad => (base bad).elim,fun z => ?_⟩; by_cases zx : z=x
    · subst z; exact ⟨fun _ => .inr xk,fun _ => .inl rfl⟩
    by_cases zj : z ∈ positions f n
    · obtain ⟨j,hj,rfl⟩ := mem_positions.mp zj; unfold near; rw [G.adj_comm (v:=x),hit _ hj,p.edge _ hj _ hk]; constructor
      · rintro (bad|e|e)
        · exact (zx bad).elim
        · exact .inl (congrArg f e)
        · exact .inr e
      · rintro (e|e)
        · exact .inr (.inl (p.inj _ hj _ hk e))
        · exact .inr (.inr e)
    have zk : z≠f k := fun e => zj (mem_positions.mpr ⟨k,hk,e.symm⟩); have outg : z ∉ positions g n := by
      intro h; obtain ⟨i,hi,e⟩ := mem_positions.mp h; dsimp [g] at e; split at e
      · exact zx e.symm
      · exact zj (mem_positions.mpr ⟨_,hi,e⟩)
    let A := contactIndices G n f z; let B := contactIndices G n g z; have counts : A.card=B.card := ((all_triples hg radiusThree p seven maximal missing zj).count seven).trans
        ((all_triples hg radiusThree q seven maximal missing outg).count seven).symm
    have same : A.erase k = B.erase k := by
      ext i; by_cases eq : i=k
      · simp [eq]
      · simp [A,B,contactIndices,g,eq]
    have eqMem : k ∈ A ↔ k ∈ B := by
      by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [ha,hb]
      · have cnt := card_erase_add_one ha; rw [same,erase_eq_of_notMem hb] at cnt; omega
      · have cnt := card_erase_add_one hb; rw [←same,erase_eq_of_notMem ha] at cnt; omega
    simpa [A,B,contactIndices,g,near,hk,zx,zk] using eqMem.symm
  let index := fun x => (assign x).choose; have rep (x : V) := (assign x).choose_spec; have hb (x : V) : index x<n := (rep x).1; have hs (i : ℕ) (hi : i<n) : index (f i)=i :=
    p.inj _ (hb _) _ hi ((rep (f i)).2.1 (mem_positions.mpr ⟨i,hi,rfl⟩)).symm
  refine ⟨index,hb,hs,fun x y => ?_⟩
  calc
    near G x y ↔ near G x (f (index y)) := (rep y).2.2 x
    _ ↔ near G (f (index y)) x := near_comm _ _
    _ ↔ near G (f (index y)) (f (index x)) := (rep x).2.2 _
    _ ↔ near G (f (index x)) (f (index y)) := near_comm _ _
    _ ↔ _ := by unfold near; rw [p.edge _ (hb _) _ (hb _)]; exact or_congr ⟨p.inj _ (hb _) _ (hb _),congrArg f⟩ Iff.rfl
end
section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
def radius (G : SimpleGraph V) := sInf (Set.range (ecc G))
theorem radius_le (G : SimpleGraph V) (v : V) : radius G ≤ ecc G v := Nat.sInf_le ⟨v,rfl⟩
private theorem five_small (hg : G.Connected) {f : ℕ → V} (p : Layout G 5 true f) (maximal : Longest G (5-1)) (claw : NoClaw G) : ecc G (f 0) ≤ 2 := by
  apply Finset.sup_le; intro z _; have within (k : ℕ) (hk : k<5) : G.dist (f 0) (f k) ≤ 2 := by
    have casesK : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := (by omega); rcases casesK with rfl|rfl|rfl|rfl|rfl
    · simp
    · rw [dist_eq_one_iff_adj.mpr (p.consecutive (i:=0) (by decide))]; decide
    · have t : G.dist (f 0) (f 2) ≤ G.dist (f 0) (f 1)+G.dist (f 1) (f 2) := hg.dist_triangle; rw [dist_eq_one_iff_adj.mpr (p.consecutive (i:=0) (by decide)),
        dist_eq_one_iff_adj.mpr (p.consecutive (i:=1) (by decide))] at t
      exact t
    · have t : G.dist (f 0) (f 3) ≤ G.dist (f 0) (f 4)+G.dist (f 4) (f 3) := hg.dist_triangle
      rw [dist_eq_one_iff_adj.mpr ((p.edge 0 (by decide) 4 (by decide)).mpr (by simp [step])), dist_eq_one_iff_adj.mpr (p.consecutive (i:=3) (by decide)).symm] at t
      exact t
    · rw [dist_eq_one_iff_adj.mpr ((p.edge 0 (by decide) 4 (by decide)).mpr (by simp [step]))]; decide
  by_cases hz : z ∈ positions f 5
  · obtain ⟨k,hk,rfl⟩ := mem_positions.mp hz; exact within k hk
  obtain ⟨v,hv,vz⟩ := (p.dominates hg (by decide) maximal claw z).resolve_left hz; obtain ⟨i,hi,rfl⟩ := mem_positions.mp hv; obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,ea,eb,ec⟩ :=
    p.threeContacts (by decide) maximal claw hz ⟨i,hi,vz.symm⟩
  have someNear : ∃ k, (k=0 ∨ k=1 ∨ k=4) ∧ G.Adj z (f k) := by
    by_contra! none; have no (k : ℕ) (h : G.Adj z (f k)) : k≠0 ∧ k≠1 ∧ k≠4 := ⟨fun e => none k (.inl e) h,fun e => none k (.inr (.inl e)) h,fun e => none k (.inr (.inr e)) h⟩
    have := no _ ea; have := no _ eb; have := no _ ec; omega
  obtain ⟨k,good,e⟩ := someNear; have one : G.dist (f 0) (f k) ≤ 1 := by
    rcases good with rfl|rfl|rfl
    · simp
    · exact le_of_eq (dist_eq_one_iff_adj.mpr (p.consecutive (i:=0) (by decide)))
    · exact le_of_eq (dist_eq_one_iff_adj.mpr ((p.edge 0 (by decide) 4 (by decide)).mpr (by simp [step])))
  have t : G.dist (f 0) z ≤ G.dist (f 0) (f k)+G.dist (f k) z := hg.dist_triangle; rw [dist_eq_one_iff_adj.mpr e.symm] at t; omega
theorem radius_classes (hg : G.Connected) (radiusThree : ∀ x, 3≤ecc G x) (missing : ¬saving G 2) : ∃ n f idx, 7≤n ∧ n%2=1 ∧ Layout G n true f ∧ CycleClasses G n f idx := by
  let : Nonempty V := hg.nonempty; obtain ⟨v⟩ := hg.nonempty; have D := (radiusThree v).trans (ecc_le_diam G v); obtain ⟨m,g,path,lower,maximal⟩ := longest_path hg
  obtain ⟨x,hole⟩ := longest_closes hg path maximal (by omega) missing; have max' : Longest G (m+1-1) := (by simpa [Longest] using maximal); have six : 6≤m+1 := by
    by_contra neg; have eq : m=4 := (by omega); subst m; have upper := five_small hg hole max' (noClaw_of_missing hg missing); have low := radiusThree (putLast g 4 x 0); omega
  have odd := hole.oddHole hg six max' missing; have seven : 7≤m+1 := (by omega); obtain ⟨idx,C⟩ := cycle_classes hg radiusThree hole seven max' missing
  exact ⟨_,_,idx,seven,odd,hole,C⟩
end
section
variable {V : Type*} [Fintype V]
def bipartiteNumber (G : SimpleGraph V) := (univ.filter (fun P : Finset V => ∃ f, proper G P f)).sup Finset.card
def connectedDominationNumber (G : SimpleGraph V) := sInf {k : ℕ | ∃ K : Finset V, linked G K ∧ (∀ z, covered G K z) ∧ K.card=k}
theorem structure_of_equality_radius_three (G : SimpleGraph V) (hg : G.Connected) (three : 3≤radius G) (eq : bipartiteNumber G=connectedDominationNumber G+1) :
    ∃ n f idx, 7≤n ∧ n%2=1 ∧ Layout G n true f ∧ CycleClasses G n f idx := by
  have missing : ¬saving G 2 := by
    rintro ⟨P,K,col,linkedK,dom,adv⟩; have small : connectedDominationNumber G ≤ K.card := Nat.sInf_le (show K.card ∈ {k : ℕ | ∃ S : Finset V, linked G S ∧
        (∀ z, covered G S z) ∧ S.card=k} from ⟨K,linkedK,dom,rfl⟩)
    have large : P.card ≤ bipartiteNumber G := le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ P,col⟩)
    omega
  exact radius_classes hg (fun x => three.trans (radius_le G x)) missing
end
section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
private def adjacentClasses (n i : ℕ) : Finset ℕ := {i,successor n i,predecessor n i}
private theorem mem_adjacentClasses {n i j : ℕ} (hi : i<n) (hj : j<n) :
    j ∈ adjacentClasses n i ↔ i=j ∨ step n true i j := by
  simp only [adjacentClasses,mem_insert,mem_singleton,step,successor,predecessor, true_and, eq_self]
  split_ifs <;> omega
private theorem step_next {n i : ℕ} (_hi : i<n) : step n true i (successor n i) := by
  unfold step successor
  split <;> grind
omit [Fintype V] in private theorem class_independent {n f idx} (h : CycleClasses G n f idx)
    (seven : 7≤n) (A : Finset V) (ind : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) : 2*A.card≤n := by
  let I := A.image idx
  have unique {x y : V} (hx : x∈A) (hy : y∈A) (eq : idx x=idx y) : x=y := by
    exact ((h.relation x y).mpr (.inl eq)).resolve_right (ind x hx y hy)
  have size : I.card=A.card := card_image_iff.mpr (fun _ hx _ hy eq => unique hx hy eq)
  have bounds {i} (hi : i∈I) : i<n := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi; exact h.bound x
  have next_lt {i : ℕ} (hi : i<n) : successor n i<n := by unfold successor; split <;> omega
  let J := I.image (successor n)
  have sizeJ : J.card=I.card := card_image_iff.mpr (by
    intro i hi j hj eq
    have il := bounds hi; have jl := bounds hj
    unfold successor at eq; split_ifs at eq <;> omega)
  have dis : Disjoint I J := disjoint_left.mpr (by
    intro j hj inJ
    obtain ⟨y,hy,yj⟩ := mem_image.mp hj
    obtain ⟨i,hi,ij⟩ := mem_image.mp inJ
    obtain ⟨x,hx,xi⟩ := mem_image.mp hi
    have touch : step n true (idx x) (idx y) := by rw [xi,yj,←ij]; exact step_next (bounds hi)
    have eq : x=y := ((h.relation x y).mpr (.inr touch)).resolve_right (ind x hx y hy)
    have il := bounds hi
    have impossible : successor n i ≠ i := by unfold successor; split <;> omega
    exact impossible (ij.trans (yj.symm.trans ((congrArg idx eq).symm.trans xi))))
  have sub : I∪J ⊆ range n := by
    intro j hj
    apply mem_range.mpr
    rcases mem_union.mp hj with a|b
    · exact bounds a
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp b; exact next_lt (bounds hi)
  have count := card_le_card sub
  rw [card_union_of_disjoint dis,card_range,sizeJ,size] at count
  omega
private theorem bipartite_upper {n f idx} (h : CycleClasses G n f idx)
    (seven : 7≤n) (odd : n%2=1) : bipartiteNumber G≤n-1 := by
  apply Finset.sup_le
  intro P hp
  obtain ⟨c,hc⟩ := (mem_filter.mp hp).2
  let A := P.filter (fun x => c x=true)
  let B := P \ A
  have boundA := class_independent h seven A (by
    intro x hx y hy adj
    obtain ⟨xp,xc⟩ := mem_filter.mp hx; obtain ⟨yp,yc⟩ := mem_filter.mp hy
    exact hc x xp y yp adj (xc.trans yc.symm))
  have isFalse {x} (hx : x∈B) : c x=false := by
    have ⟨a,b⟩ := mem_sdiff.mp hx
    cases ex : c x with
    | false => rfl
    | true => exact (b (mem_filter.mpr ⟨a,ex⟩)).elim
  have boundB := class_independent h seven B (by
    intro x hx y hy adj
    exact hc x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 adj ((isFalse hx).trans (isFalse hy).symm))
  have cnt : B.card+A.card=P.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega
private def footprint {n : ℕ} (idx : V → ℕ) (S : Finset V) :=
  S.biUnion (fun x => adjacentClasses n (idx x))
omit [Fintype V] in private theorem footprint_grows {n f idx} (h : CycleClasses G n f idx) {S : Finset V} {u v : V}
    (hu : u∈S) (uv : G.Adj u v) :
    (footprint (n:=n) idx (insert v S)).card ≤ (footprint (n:=n) idx S).card+1 := by
  let A := footprint (n:=n) idx S
  let B := adjacentClasses n (idx v)
  have eq : footprint (n:=n) idx (insert v S)=A∪B := by simp [footprint,A,B,union_comm]
  rw [eq]
  change (A∪B).card ≤ A.card+1
  have old : adjacentClasses n (idx u) ⊆ A := fun _ hx => mem_biUnion.mpr ⟨u,hu,hx⟩
  rcases (h.relation u v).mp (.inr uv) with same|stepUV
  · have inc : B⊆A := by simpa only [B,←same] using old
    rw [union_eq_left.mpr inc]; omega
  by_cases same : idx u=idx v
  · have inc : B⊆A := by simpa only [B,←same] using old
    rw [union_eq_left.mpr inc]; omega
  have iu := h.bound u; have iv := h.bound v
  have vu : step n true (idx v) (idx u) := by unfold step at *; tauto
  have pair : ({idx u,idx v}:Finset ℕ) ⊆ A∩B := by
    intro j hj
    rcases mem_insert.mp hj with a|b
    · subst j; exact mem_inter.mpr ⟨old ((mem_adjacentClasses iu iu).mpr (.inl rfl)),
        (mem_adjacentClasses iv iu).mpr (.inr vu)⟩
    · obtain rfl := mem_singleton.mp b
      exact mem_inter.mpr ⟨old ((mem_adjacentClasses iu iv).mpr (.inr stepUV)),
        (mem_adjacentClasses iv iv).mpr (.inl rfl)⟩
  have overlap : 2≤(A∩B).card := by simpa [same] using card_le_card pair
  have bound : B.card≤3 := by
    have := card_insert_le (idx v) ({successor n (idx v),predecessor n (idx v)} : Finset ℕ)
    have := card_insert_le (successor n (idx v)) ({predecessor n (idx v)} : Finset ℕ)
    simp only [card_singleton] at *
    unfold B adjacentClasses; omega
  have count := card_union_add_card_inter A B
  change (A∪B).card ≤ A.card+1
  omega
omit [Fintype V] in private theorem footprint_bound_from {n f idx} (h : CycleClasses G n f idx)
    {K : Finset V} (conn : linked G K) (S : Finset V) (sub : S⊆K) (non : S.Nonempty)
    (adv : (footprint (n:=n) idx S).card ≤ S.card+2) :
    (footprint (n:=n) idx K).card ≤ K.card+2 := by
  by_cases done : K⊆S
  · rwa [subset_antisymm sub done] at adv
  obtain ⟨w,hw,out⟩ := Finset.not_subset.mp done
  obtain ⟨r,hr⟩ := non
  obtain ⟨a,b,ha,hb,edge⟩ := crosses (G.induce (K : Set V)) conn
    (A:=fun z => z.val∈S) (u:=⟨r,sub hr⟩) (v:=⟨w,hw⟩) hr out
  have new := footprint_grows h ha (show G.Adj a.val b.val from edge)
  have sub' : insert b.val S⊆K := insert_subset b.property sub
  apply footprint_bound_from h conn (insert b.val S) sub' ⟨b.val,mem_insert_self _ _⟩
  rw [card_insert_of_notMem hb]
  omega
termination_by K.card-S.card
decreasing_by
  have enough := card_le_card sub'
  rw [card_insert_of_notMem hb] at *
  omega
omit [Fintype V] in private theorem dominating_lower {n f idx} (h : CycleClasses G n f idx)
    {K : Finset V} (conn : linked G K) (dom : ∀ z, covered G K z) : n ≤ K.card+2 := by
  obtain ⟨⟨r,hr⟩⟩ := conn.nonempty
  have init : (footprint (n:=n) idx {r}).card ≤ ({r} : Finset V).card+2 := by
    have outer := card_insert_le (idx r) ({successor n (idx r),predecessor n (idx r)} : Finset ℕ)
    have inner := card_insert_le (successor n (idx r)) ({predecessor n (idx r)} : Finset ℕ)
    simp only [footprint, singleton_biUnion, adjacentClasses, card_singleton] at *
    omega
  have count := footprint_bound_from h conn {r} (singleton_subset_iff.mpr hr) ⟨r,mem_singleton_self _⟩ init
  have sub : range n ⊆ footprint (n:=n) idx K := by
    intro i hi
    have il := mem_range.mp hi
    have rep := h.sectionIndex i il
    rcases dom (f i) with inside|⟨z,hz,edge⟩
    · exact mem_biUnion.mpr ⟨f i,inside,(mem_adjacentClasses (h.bound _) il).mpr (.inl rep)⟩
    · have near' := (h.relation z (f i)).mp (.inr edge)
      rw [rep] at near'
      exact mem_biUnion.mpr ⟨z,hz,(mem_adjacentClasses (h.bound _) il).mpr near'⟩
  have cover := card_le_card sub
  rw [card_range] at cover
  omega
theorem invariants_of_odd_cycle_classes (hg : G.Connected) {n f idx} (seven : 7≤n)
    (odd : n%2=1) (h : CycleClasses G n f idx) :
    bipartiteNumber G=n-1 ∧ connectedDominationNumber G=n-2 := by
  have h0 := h.sectionIndex 0 (by omega)
  have h1 := h.sectionIndex 1 (by omega)
  let : Nontrivial V := ⟨⟨f 0,f 1,fun e => by have := congrArg idx e; omega⟩⟩
  obtain ⟨P,K,col,conn,dom,adv⟩ := one_saving G hg
  let sizes := {k : ℕ | ∃ S : Finset V, linked G S ∧ (∀ z,covered G S z) ∧ S.card=k}
  have existsK : K.card∈sizes := ⟨K,conn,dom,rfl⟩
  have small : connectedDominationNumber G≤K.card := Nat.sInf_le existsK
  have large : P.card≤bipartiteNumber G := le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ P,col⟩)
  obtain ⟨S,sc,sd,sz⟩ := Nat.sInf_mem (show sizes.Nonempty from ⟨_,existsK⟩)
  have low := dominating_lower h sc sd
  change S.card=connectedDominationNumber G at sz
  have high := bipartite_upper h seven odd
  omega
end
section
variable {V : Type*} [Fintype V]
theorem equality_iff_odd_cycle_classes (G : SimpleGraph V) (hg : G.Connected) (three : 3≤radius G) :
    bipartiteNumber G=connectedDominationNumber G+1 ↔
    ∃ n f idx, 7≤n ∧ n%2=1 ∧ Layout G n true f ∧ CycleClasses G n f idx := by
  refine ⟨structure_of_equality_radius_three G hg three, ?_⟩
  rintro ⟨n,f,idx,seven,odd,_,h⟩
  obtain ⟨hb,hd⟩ := invariants_of_odd_cycle_classes hg seven odd h
  omega
#print axioms equality_iff_odd_cycle_classes
#print axioms invariants_of_odd_cycle_classes
end
end SquarePeriphery
