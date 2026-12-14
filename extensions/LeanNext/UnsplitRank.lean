module

public import LeanNext.CompressionRank
public import Conjectures.Erdos272.TriplePrice

/-! The no-short, unsplit branch of Lemma 8.4 (lem:compressed) in
paper/tex/middle.tex and the private-triple argument in paper/tex/rank.tex,
Section mid:rank, equation mid:rankgoal. For large minima an alternative
price suffices. We use all triples, including progression triples, but
give each such triple to at most one progression row. This proves the
family-size bound directly in this range without finite price tables. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.UnsplitRank
open Finset WitnessSplit RankOverlap TriplePrice
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n k d i j : ℕ} {X Y P T : Block}

/-! ### Crooked rows -/

/-- Among all nonsingleton progressions inside X, first minimize the
step, then maximize the length at this step. -/
theorem min_run (size : 2 ≤ X.card) :
    ∃ d : ℕ, ∃ P ⊆ X, Line P d ∧ 2 ≤ P.card ∧
      (∀ Q ⊆ X, ∀ e, Line Q e → 2 ≤ Q.card → d ≤ e) ∧
      (∀ Q ⊆ X, Line Q d → Q.card ≤ P.card) := by
  let has := fun e : ℕ => ∃ Q ⊆ X, Line Q e ∧ 2 ≤ Q.card
  have ex : ∃ e, has e := by
    obtain ⟨Q,sub,c⟩ := exists_subset_card_eq size
    obtain ⟨e,he⟩ := small_ap (card_pos.mp (show 0 < Q.card by omega)) c.le
    exact ⟨e,Q,sub,he,c.ge⟩
  let d := Nat.find ex
  obtain ⟨R,sr,lr,cr⟩ := (show has d from Nat.find_spec ex)
  let A := X.powerset.filter (fun Q => Line Q d)
  have hr : R ∈ A := mem_filter.mpr ⟨mem_powerset.mpr sr,lr⟩
  obtain ⟨P,hp,mx⟩ := exists_max_image A card ⟨R,hr⟩
  obtain ⟨sp,lp⟩ := mem_filter.mp hp
  refine ⟨d,P,mem_powerset.mp sp,lp,cr.trans (mx R hr),?_,?_⟩
  · intro Q sq e lq cq
    exact Nat.find_min' ex (show has e from ⟨Q,sq,lq,cq⟩)
  · intro Q sq lq
    exact mx Q (mem_filter.mpr ⟨mem_powerset.mpr sq,lq⟩)

private def tri (x y z : ℤ) : Block := {x,y,z}

private theorem tri_sub {x y z : ℤ} (a : x ∈ X) (b : y ∈ X) (c : z ∈ X) :
    tri x y z ⊆ X := by
  intro p hp
  simp only [tri,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact a
  · exact b
  exact c

private theorem tri_card {x y z : ℤ} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (tri x y z).card = 3 := by
  simp [tri,xy,xz,yz]

/-- Consecutive pairs at the least possible step are rigid. Any
progression of X containing such a pair has that step, hence cannot
reach outside its maximal run. -/
theorem run_charge (sub : P ⊆ X) (lp : Line P d)
    (low : ∀ Q ⊆ X, ∀ e, Line Q e → 2 ≤ Q.card → d ≤ e)
    (high : ∀ Q ⊆ X, Line Q d → Q.card ≤ P.card) :
    (P.card - 1) * (X \ P).card ≤ (privateSet X).card := by
  let A := P.erase (hi P) ×ˢ (X \ P)
  let f : ℤ × ℤ → Block := fun p => tri p.1 (p.1 + d) p.2
  have pos := lp.pos
  have parts (p : ℤ × ℤ) (hp : p ∈ A) :
      p.1 ∈ P ∧ p.1 + d ∈ P ∧ p.2 ∈ X ∧ p.2 ∉ P := by
    obtain ⟨h,g⟩ := mem_product.mp hp
    obtain ⟨ne,m⟩ := mem_erase.mp h
    exact ⟨m, lp.next m (hi_mem lp.ne) (lt_of_le_of_ne (le_hi m) ne),mem_sdiff.mp g⟩
  have inj : Set.InjOn f (↑A : Set (ℤ × ℤ)) := by
    intro p hp q hq eq
    obtain ⟨a,b,_,c⟩ := parts p hp
    obtain ⟨u,v,_,w⟩ := parts q hq
    have e : p.2 = q.2 := by
      have h : p.2 ∈ f q := eq ▸ (show p.2 ∈ f p by simp [f,tri])
      simp only [f,tri,mem_insert,mem_singleton] at h
      rcases h with h|h|h
      · exact (c (h.symm ▸ u)).elim
      · exact (c (h.symm ▸ v)).elim
      exact h
    have le (r s : ℤ × ℤ) (hr : r.1 ∈ P) (hs : s.2 ∉ P) (e : f r = f s) :
        s.1 ≤ r.1 := by
      have h : r.1 ∈ f s := e ▸ (show r.1 ∈ f r by simp [f,tri])
      simp only [f,tri,mem_insert,mem_singleton] at h
      have ne : r.1 ≠ s.2 := fun he => hs (he ▸ hr)
      omega
    exact Prod.ext (le_antisymm (le q p u c eq.symm) (le p q a w eq)) e
  have cover : A.image f ⊆ privateSet X := by
    intro T ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨a,b,c,hz⟩ := parts p hp
    refine mem_private.mpr ⟨?_,tri_card (by omega : p.1 ≠ p.1 + d)
      (fun h => hz (h ▸ a)) (fun h => hz (h ▸ b)),?_⟩
    · exact tri_sub (sub a) (sub b) c
    rintro ⟨Q,sq,⟨e,lq⟩,u⟩
    have x := u (show p.1 ∈ f p by simp [f,tri])
    have y := u (show p.1 + d ∈ f p by simp [f,tri])
    have z := u (show p.2 ∈ f p by simp [f,tri])
    have two : 2 ≤ Q.card := card_ge_two.mpr (by
      have := lo_le x
      have := le_hi y
      omega)
    have eq : e = d := by
      have := low Q sq e lq two
      have := lq.sep x y (by omega)
      omega
    subst e
    have h := high (P ∪ Q) (union_subset sub sq) (lp.join lq a x)
    have g : P = P ∪ Q := eq_of_subset_of_card_le subset_union_left h
    exact hz (g.symm ▸ (show p.2 ∈ P ∪ Q from mem_union_right _ z))
  have h := card_le_card cover
  rw [card_image_of_injOn inj] at h
  simpa only [A,card_product,card_erase_of_mem (hi_mem lp.ne)] using h

/-- A crooked row of size s supplies at least s−2 private triples.
This counts triples, not merely distinct adjacent pairs. -/
theorem crooked_charge (bad : ¬ AP X) :
    X.card - 2 ≤ (privateSet X).card := by
  by_cases size : 2 ≤ X.card
  · obtain ⟨d,P,sub,lp,two,low,high⟩ := min_run size
    have one : 1 ≤ (X \ P).card := card_pos.mpr
      (sdiff_nonempty.mpr fun h => bad ((Subset.antisymm sub h) ▸ lp.ap))
    have sum := card_sdiff_add_card_eq_card sub
    have prod : (P.card - 1 - 1 + 1) * ((X \ P).card - 1 + 1) =
        (P.card - 1) * (X \ P).card := by
      rw [Nat.sub_add_cancel (show 1 ≤ P.card - 1 by omega), Nat.sub_add_cancel one]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at prod
    exact le_trans (by omega) (run_charge sub lp low high)
  omega

/-! ### Progression rows -/

/-- Use k−1 triples for rows longer than k and k−2 at length k. -/
def quota (k : ℕ) (X : Block) := min (k - 1) (X.card - 2)

/- A span of at least 3(k−1) allows steps 1,2,3. In each consecutive
group of three positions reserve its last position for step 3. Of the
first two, reserve the even offset for step 2 and the other for step 1.
For shorter spans one or two possible steps suffice. -/
private def tick (d i : ℕ) : ℤ :=
  if d = 3 then 3 else if d = 2 then 2 - (i : ℤ) % 2 else 1 + (i : ℤ) % 2

private def offset (k : ℕ) (w : ℤ) (d i : ℕ) : ℤ :=
  if 3 * ((k : ℤ) - 1) ≤ w then 3 * (i : ℤ) + tick d i
  else if 2 * ((k : ℤ) - 1) ≤ w then 2 * (i : ℤ) + d
  else (i : ℤ) + 1

private theorem steps (lx : Line X d) (sub : X ⊆ board n)
    (hk : 5 ≤ k) (rangeN : n ≤ 3*k) (size : k ≤ X.card) :
    1 ≤ d ∧ d ≤ 3 ∧ ((k : ℤ) - 1) * d ≤ hi X - lo X := by
  have h := (lx.bounds sub).2.2
  refine ⟨lx.pos,?_,?_⟩
  · by_contra! four
    have := Nat.mul_le_mul (show k - 1 ≤ X.card - 1 by omega) four
    omega
  rw [lx.width]
  exact mul_le_mul_of_nonneg_right (by omega) (by omega)

private theorem offset_ok {s : ℕ} {w : ℤ}
    (hd : 1 ≤ d) (hd' : d ≤ 3) (size : k ≤ s)
    (hw : w = ((s : ℤ) - 1) * d) (im : i < k - 1) (ii : i < s - 2) :
    0 < offset k w d i ∧ offset k w d i < w ∧ (d : ℤ) ∣ offset k w d i := by
  have opts : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases opts with rfl|rfl|rfl <;> norm_num [offset,tick] at hw ⊢ <;> split
  all_goals omega

private theorem tick_bounds (d i : ℕ) : 1 ≤ tick d i ∧ tick d i ≤ 3 := by
  unfold tick
  split
  · omega
  split <;> omega

private theorem offset_inj {e : ℕ} {w : ℤ}
    (hd : 1 ≤ d ∧ d ≤ 3 ∧ ((k : ℤ) - 1) * d ≤ w)
    (he : 1 ≤ e ∧ e ≤ 3 ∧ ((k : ℤ) - 1) * e ≤ w)
    (eq : offset k w d i = offset k w e j) : d = e ∧ i = j := by
  have dd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  have ee : e = 1 ∨ e = 2 ∨ e = 3 := by omega
  unfold offset at eq
  split at eq
  · have h := tick_bounds d i
    have g := tick_bounds e j
    have ij : i = j := by omega
    subst j
    refine ⟨?_,rfl⟩
    rcases dd with rfl|rfl|rfl <;> rcases ee with rfl|rfl|rfl <;>
      norm_num [tick] at eq ⊢ <;> omega
  split at eq <;> rcases dd with rfl|rfl|rfl <;> rcases ee with rfl|rfl|rfl <;>
    norm_num at hd he eq ⊢ <;> omega

private def point (k : ℕ) (X : Block) (i : ℕ) : ℤ :=
  lo X + offset k (hi X - lo X) (step X) i

private def code (k : ℕ) (X : Block) (i : ℕ) : Block :=
  tri (lo X) (point k X i) (hi X)

private theorem point_info (ap : AP X) (sub : X ⊆ board n)
    (hk : 5 ≤ k) (rangeN : n ≤ 3*k) (size : k ≤ X.card) (hi' : i < quota k X) :
    lo X < point k X i ∧ point k X i < hi X ∧ point k X i ∈ X := by
  obtain ⟨hd,hu,_⟩ := steps ap.line sub hk rangeN size
  obtain ⟨im,ii⟩ := lt_min_iff.mp hi'
  obtain ⟨a,b,c⟩ := offset_ok hd hu size ap.line.width im ii
  unfold point
  refine ⟨by omega,by omega,?_⟩
  apply (ap.line.mem_iff (lo_mem ap.ne)).mpr
  exact ⟨by omega,by omega,by simpa only [add_sub_cancel_left] using c⟩

private theorem tri_inj {a b c x y z : ℤ} (ab : a < b) (bc : b < c)
    (xy : x < y) (yz : y < z) (eq : tri a b c = tri x y z) :
    a = x ∧ b = y ∧ c = z := by
  have outer {r s t u v w : ℤ} (rs : r < s) (st : s < t)
      (h : tri r s t = tri u v w) : r ≤ u ∧ w ≤ t := by
    have f : u ∈ tri r s t := by rw [h]; simp [tri]
    have g : w ∈ tri r s t := by rw [h]; simp [tri]
    simp only [tri,mem_insert,mem_singleton] at f g
    omega
  have l := outer ab bc eq
  have r := outer xy yz eq.symm
  have m : b ∈ tri x y z := by rw [← eq]; simp [tri]
  simp only [tri,mem_insert,mem_singleton] at m
  omega

private theorem code_inj (ap : AP X) (bp : AP Y) (sx : X ⊆ board n) (sy : Y ⊆ board n)
    (hk : 5 ≤ k) (rangeN : n ≤ 3*k) (cx : k ≤ X.card) (cy : k ≤ Y.card)
    (ii : i < quota k X) (jj : j < quota k Y) (eq : code k X i = code k Y j) :
    X = Y ∧ i = j := by
  obtain ⟨a,b,_⟩ := point_info ap sx hk rangeN cx ii
  obtain ⟨u,v,_⟩ := point_info bp sy hk rangeN cy jj
  obtain ⟨l,m,r⟩ := tri_inj a b u v eq
  have dx := steps ap.line sx hk rangeN cx
  have dy := steps bp.line sy hk rangeN cy
  unfold point at m
  rw [l,r] at m dx
  obtain ⟨ds,ij⟩ := offset_inj dx dy (add_left_cancel m)
  exact ⟨ap.line.ext (ds.symm ▸ bp.line) l r,ij⟩

/-! ### Joint packing -/

private def bill (k : ℕ) (X : Block) : Family :=
  if AP X then (range (quota k X)).image (code k X) else privateSet X

private theorem bill_card (sub : X ⊆ board n) (hk : 5 ≤ k)
    (rangeN : n ≤ 3*k) (size : k ≤ X.card) : quota k X ≤ (bill k X).card := by
  unfold bill
  split
  next ap =>
    have inj : Set.InjOn (code k X) (↑(range (quota k X)) : Set ℕ) := by
      intro i hi' j hj eq
      exact (code_inj ap ap sub sub hk rangeN size size
        (mem_range.mp hi') (mem_range.mp hj) eq).2
    rw [card_image_of_injOn inj,card_range]
  next bad =>
    exact (min_le_right _ _).trans (crooked_charge bad)

private theorem bill_mem (sub : X ⊆ board n) (hk : 5 ≤ k)
    (rangeN : n ≤ 3*k) (size : k ≤ X.card) (ht : T ∈ bill k X) :
    T ⊆ X ∧ T.card = 3 := by
  unfold bill at ht
  split at ht
  next ap =>
    obtain ⟨i,hi',rfl⟩ := mem_image.mp ht
    obtain ⟨a,b,c⟩ := point_info ap sub hk rangeN size (mem_range.mp hi')
    exact ⟨tri_sub (lo_mem ap.ne) c (hi_mem ap.ne),tri_card a.ne (a.trans b).ne b.ne⟩
  next =>
    exact ⟨(mem_private.mp ht).1,(mem_private.mp ht).2.1⟩

private theorem collision (good : Good F) (inside : Inside n F) (minimum : NoShort F k)
    (hk : 5 ≤ k) (rangeN : n ≤ 3*k) (hx : X ∈ F) (hy : Y ∈ F)
    (tx : T ∈ bill k X) (ty : T ∈ bill k Y) : X = Y := by
  have sx := inside hx
  have sy := inside hy
  have cx := minimum X hx
  have cy := minimum Y hy
  have ux := (bill_mem sx hk rangeN cx tx).1
  have uy := (bill_mem sy hk rangeN cy ty).1
  unfold bill at tx ty
  by_cases ap : AP X
  · rw [ite_eq_left ap] at tx
    by_cases bp : AP Y
    · rw [ite_eq_left bp] at ty
      obtain ⟨i,hi',eq⟩ := mem_image.mp tx
      obtain ⟨j,hj,eq'⟩ := mem_image.mp ty
      exact (code_inj ap bp sx sy hk rangeN cx cy
        (mem_range.mp hi') (mem_range.mp hj) (eq.trans eq'.symm)).1
    rw [ite_eq_right bp] at ty
    exact (TriplePrice.unique good hy hx ty ux).symm
  rw [ite_eq_right ap] at tx
  exact TriplePrice.unique good hx hy tx uy

/-- Every row gets its quota. The only family assumptions are the true
intersection property, containment on the board and the minimum size. -/
theorem pack_quota (good : Good F) (inside : Inside n F) (minimum : NoShort F k)
    (hk : 5 ≤ k) (rangeN : n ≤ 3*k) : ∑ X ∈ F, quota k X ≤ n.choose 3 := by
  have dis : Set.PairwiseDisjoint (↑F : Set Block) (bill k) := by
    intro X hx Y hy ne
    apply disjoint_left.mpr
    intro T tx ty
    exact ne (collision good inside minimum hk rangeN hx hy tx ty)
  have sub : F.biUnion (bill k) ⊆ powersetCard 3 (board n) := by
    intro T ht
    obtain ⟨X,hx,h⟩ := mem_biUnion.mp ht
    obtain ⟨sx,c⟩ := bill_mem (inside hx) hk rangeN (minimum X hx) h
    exact mem_powersetCard.mpr ⟨sx.trans (inside hx),c⟩
  have c := card_le_card sub
  rw [card_biUnion dis,card_powersetCard,card_board] at c
  exact le_trans (sum_le_sum fun X hx =>
    bill_card (inside hx) hk rangeN (minimum X hx)) c

/-- Analogue of mid:rankgoal with the actual k-layer as the only loss. -/
theorem price (good : Good F) (inside : Inside n F) (minimum : NoShort F k)
    (hk : 5 ≤ k) (rangeN : n ≤ 3*k) :
    (k - 1) * F.card ≤ n.choose 3 + (level F k).card := by
  have h : ∑ _X ∈ F, (k - 1) ≤
      ∑ X ∈ F, (quota k X + if X.card = k then 1 else 0) := by
    apply sum_le_sum
    intro X hx
    have := minimum X hx
    unfold quota
    split <;> omega
  rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_add_distrib,← sum_filter,
    sum_const,smul_eq_mul,Nat.mul_one] at h
  exact le_trans h (Nat.add_le_add_right (pack_quota good inside minimum hk rangeN) _)

/-- At n ≤ 3k, compression pays the loss down to at most n. -/
theorem rank_price (good : Good F) (inside : Inside n F) (minimum : NoShort F k)
    (ns : Unsplit F k) (hk : 5 ≤ k) (rangeN : n ≤ 3*k) :
    (k - 1) * F.card ≤ n.choose 3 + n := by
  have h := (CompressionRank.incidence good inside ns hk).1
  exact (price good inside minimum hk rangeN).trans (Nat.add_le_add_left (by omega) _)

/-! ### Comparison with the construction -/

private theorem pair_count (n : ℕ) : 2 * n.choose 2 + n = n*n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show (n+1).choose 2 = n.choose 1 + n.choose 2 from Nat.choose_succ_succ n 1,
        Nat.choose_one_right]
    nlinarith only [ih]

private theorem triple_count (n : ℕ) :
    3 * n.choose 3 + 2 * n.choose 2 = n * n.choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show (n+1).choose 3 = n.choose 2 + n.choose 3 from Nat.choose_succ_succ n 2,
        show (n+1).choose 2 = n.choose 1 + n.choose 2 from Nat.choose_succ_succ n 1,
        Nat.choose_one_right]
    nlinarith only [pair_count n,ih]

private theorem compare {q : ℕ} (h : n ≤ 3*q + 2) :
    n.choose 3 ≤ q * n.choose 2 := by
  have m := Nat.mul_le_mul_right (n.choose 2) h
  nlinarith only [m,triple_count n]

/-- Uniform version when there is enough slack to dispense with the
incidence hypothesis altogether. -/
theorem uniform (good : Good F) (inside : Inside n F) (minimum : NoShort F k)
    (hk : 5 ≤ k) (rangeN : n + 4 ≤ 3*k) : F.card ≤ n.choose 2 := by
  have h : ∑ _X ∈ F, (k - 2) ≤ ∑ X ∈ F, quota k X := by
    apply sum_le_sum
    intro X hx
    have := minimum X hx
    unfold quota
    omega
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at h
  have c := compare (q := k - 2) (n := n) (by omega)
  exact Nat.le_of_mul_le_mul_left
    (h.trans ((pack_quota good inside minimum hk (by omega)).trans c)) (by omega)

/-- In the unsplit case, rank gains the next three boards. Neither
existence of an intermediate intersection nor the two chosen avoiders
are required once the minimum size and the no-splitting property hold. -/
theorem bound (good : Good F) (inside : Inside n F) (minimum : NoShort F k)
    (ns : Unsplit F k) (hk : 5 ≤ k) (rangeN : n < 3*k) :
    F.card ≤ szabo n := by
  have h := rank_price good inside minimum ns hk rangeN.le
  have c := compare (q := k - 1) (n := n) (by omega)
  have slack : n ≤ (k - 1) * (1 + (n - 1) / 4) := by
    have := Nat.mul_le_mul_right (1 + (n - 1) / 4) (show 4 ≤ k - 1 by omega)
    omega
  have total := h.trans (Nat.add_le_add c slack)
  rw [← Nat.mul_add] at total
  have b := Nat.le_of_mul_le_mul_left total (show 0 < k - 1 by omega)
  unfold szabo base
  omega

end
end Conjectures.Erdos272.Middle.UnsplitRank
