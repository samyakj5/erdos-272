module

public import LeanNext.SevenBridge
public import LeanNext.FixedBridgeBill

/-!
A joint one-label estimate for Section lg:one and Proposition lg:high
of paper/tex/large.tex. If fewer than choose(k−1,2) triples are private,
a pair of core terms is spanned with the label. After doubling, the
entire member lies in one residue of its core step. Intersection makes
this residue common to the entire class with the same step.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridgeDoubled
open Finset TriplePrice CloseRows ShortBound WorstPoint
open scoped Classical BigOperators
noncomputable section

variable {n k d e b : ℕ} {G F : Family} {P Q X Z B : Block} {a u v y c : ℤ}

theorem doubled (lp : Line P d) (lq : Line Q e) (sub : Q ⊆ insert y P)
    (pa : a ∈ P) (pu : u ∈ P) (pv : v ∈ P)
    (qy : y ∈ Q) (qu : u ∈ Q) (qv : v ∈ Q) (lt : u < v) :
    (d : ℤ) ∣ 2*y-2*a := by
  by_cases dv : (d : ℤ) ∣ (e : ℤ)
  · have first := dvd_add (dv.trans (lq.divides qu qy)) (lp.divides pa pu)
    rw [show 2*y-2*a = 2*((y-u)+(u-a)) by ring]
    exact dvd_mul_of_dvd_right first _
  have l : u + (e : ℤ) = y := by
    rcases mem_insert.mp (sub (lq.next qu qv lt)) with eq | mem
    · exact eq
    exact (dv (by simpa using lp.divides pu mem)).elim
  have r : v - (e : ℤ) = y := by
    rcases mem_insert.mp (sub (lq.prev qu qv lt)) with eq | mem
    · exact eq
    exact (dv (by simpa using lp.divides mem pv)).elim
  rw [show 2*y-2*a = (u-a)+(v-a) by omega]
  exact dvd_add (lp.divides pa pu) (lp.divides pa pv)

theorem force (lp : Line P d) (eq : X = insert y P) (out : y ∉ P)
    (miss : (privateSet X).card < P.card.choose 2) (pa : a ∈ P) :
    (d : ℤ) ∣ 2*y-2*a := by
  by_contra no
  have paid : (powersetCard 2 P).card ≤ (privateSet X).card := by
    apply card_le_card_of_injOn (fun T : Block => insert y T)
    · intro T ht
      obtain ⟨sub,len⟩ := mem_powersetCard.mp ht
      have out' : y ∉ T := fun h => out (sub h)
      refine mem_private.mpr ⟨?_,?_,?_⟩
      · rw [eq]
        exact insert_subset (mem_insert_self _ _) (fun _ h => mem_insert_of_mem (sub h))
      · rw [card_insert_of_notMem out',len]
      rintro ⟨Q,sq,⟨stepQ,lq⟩,contain⟩
      have ne := card_pos.mp (show 0 < T.card by omega)
      have left := lo_mem ne
      have right := hi_mem ne
      rw [eq] at sq
      exact no (doubled lp lq sq pa (sub left) (sub right) (contain (mem_insert_self _ _))
        (contain (mem_insert_of_mem left)) (contain (mem_insert_of_mem right))
        (card_ge_two.mp len.ge))
    intro T ht U hu same
    have yt : y ∉ T := fun h => out ((mem_powersetCard.mp ht).1 h)
    have yu : y ∉ U := fun h => out ((mem_powersetCard.mp hu).1 h)
    change insert y T = insert y U at same
    have del := congrArg (fun S : Block => S.erase y) same
    simpa only [erase_insert yt,erase_insert yu] using del
  rw [card_powersetCard] at paid
  exact miss.not_ge paid

def cheap (k : ℕ) (S : Block) := (privateSet S).card < (k-1).choose 2

theorem aligned (h : Batch n k 1 d Z G) (hx : X ∈ G) (low : cheap k X)
    (hu : u ∈ X) (hv : v ∈ X) : (d : ℤ) ∣ 2*v-2*u := by
  have hi := h.size hx
  have pos : 0 < (fringe X).card := h.positive hx
  have lim : (fringe X).card ≤ 1 := h.count hx
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨zin,out⟩ := mem_sdiff.mp hz
  have len := core_card X
  have eq : X = insert z (core X) := by
    symm
    apply eq_of_subset_of_card_le (insert_subset zin (core_sub _))
    rw [card_insert_of_notMem out]
    omega
  have price : (privateSet X).card < (core X).card.choose 2 :=
    lt_of_lt_of_le low (Nat.choose_le_choose 2 (by omega : k-1 ≤ (core X).card))
  have line := h.line hx
  have main (x : ℤ) (tx : x ∈ X) :
      (d : ℤ) ∣ 2*x-2*lo (core X) := by
    rw [eq] at tx
    rcases mem_insert.mp tx with e|s
    · rw [e]
      exact force line eq out price (lo_mem line.ne)
    rw [show 2*x-2*lo (core X) = 2*(x-lo (core X)) by ring]
    exact dvd_mul_of_dvd_right (line.divides (lo_mem line.ne) s) _
  exact CloseRows.two_divides (main u hu) (main v hv)

def cost (n b d : ℕ) := 4*((2*n)/d+1)+6+2*(b-2)

theorem grouped (h : Batch n k 1 d Z G) (low : ∀ X ∈ G, cheap k X)
    (cap : ∀ x, (fans G x).card ≤ 2*b) : G.card ≤ cost n b d := by
  by_cases ne : G.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _
  obtain ⟨S,hs⟩ := ne
  obtain ⟨a,ha⟩ := h.ne hs
  let V := (board n).filter fun x => (d : ℤ) ∣ 2*x-2*a
  have labels : ∀ X ∈ G, fringe X ⊆ V := by
    intro X hx x tx
    obtain ⟨y,ys,yx⟩ := h.good.hits hs hx (h.ne hs)
    have xx := (mem_sdiff.mp tx).1
    exact mem_filter.mpr ⟨h.inside hx xx,CloseRows.across (aligned h hs (low S hs) ha ys)
      (aligned h hx (low X hx) yx xx)⟩
  have size : V.card ≤ (2*n)/d + 1 := by
    have map : V.card ≤ (stripe (2*n) d (2*a)).card := by
      apply card_le_card_of_injOn (fun x : ℤ => 2*x)
      · intro x hx
        obtain ⟨mem,dv⟩ := mem_filter.mp hx
        have := mem_board.mp mem
        change 2*x ∈ stripe (2*n) d (2*a)
        exact mem_stripe.mpr ⟨mem_board.mpr ⟨by omega,by omega⟩,dv⟩
      intro x _ y _ eq
      change 2*x = 2*y at eq
      omega
    have mul := (Nat.mul_le_mul_right d map).trans (stripe_bound (2*n) h.step_pos (2*a))
    have dec : V.card-1 ≤ (2*n)/d := by
      apply (Nat.le_div_iff_mul_le h.step_pos).mpr
      rw [Nat.sub_mul,one_mul]
      omega
    omega
  have same : Batch n k 1 d V G :=
    ⟨h.good,h.inside,h.long,h.step_pos,h.size,h.line,h.count,h.positive,fun X => labels X⟩
  have bound := SevenBridge.priced same cap (fun _ => 4) (fun _ _ _ => min_le_left _ _)
  rw [sum_const,smul_eq_mul] at bound
  unfold cost
  omega

def total (n k b : ℕ) := ADFinal.total (cost n b) (n/(k-2))

theorem sum_cost (n b m : ℕ) :
    (∑ i ∈ range m, cost n b (i+1)) = ADFinal.total (cost n b) m := by
  induction m with
  | zero => simp [ADFinal.total]
  | succ m ih => rw [sum_range_succ,ih,ADFinal.total]

theorem family (w : Witness F n c B) (lo : 6 ≤ k) (s : G ⊆ F)
    (cr : ∀ X ∈ G, ¬ AP X) (sz : ∀ X ∈ G, k ≤ X.card) (low : ∀ X ∈ G, cheap k X) :
    (near G 1).card ≤ total n k B.card := by
  obtain ⟨p,data⟩ := w.data
  have os : ordinary F ⊆ F := step_sub (A:=regular F) Subset.rfl 1
  have sub := union_subset s os
  have l : Data n k (ordinary F) G p := ⟨data.atlas,w.inside.sub sub,w.good.sub sub,
    fun X => cr X,fun X => sz X⟩
  have cover := l.range_cover (by omega : 3*1+2 ≤ k)
  rw [show k-1-1 = k-2 by omega] at cover
  rw [total,← sum_cost]
  refine cover.trans (sum_le_sum ?_)
  intro i _
  have part : atStep G 1 (i+1) ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have batch := l.make (by omega : 3*1+2 ≤ k) (Nat.succ_pos i)
  exact grouped batch (fun X hx => low X (part hx))
    (SevenBridge.avoider_fan w (part.trans s) batch)

end
end Conjectures.Erdos272.Middle.FixedBridgeDoubled
