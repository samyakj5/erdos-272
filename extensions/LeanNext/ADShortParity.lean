module

public import LeanNext.ADCommonPrice
public import LeanNext.ADFront

/-!
Proposition prop:pairs-long in paper/tex/pairs.tex, (eq:pairs-window).
The short-cell discount grows by 100 whenever the shifted endpoints
have a nontrivial gcd and the corresponding larger step is unblocked.
In particular, gcd two is allowed if the doubled step is occupied.
For fixed active lengths it suffices to count cells at one corner.
Moving the two inner endpoints toward one another only adds cells.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADShortParity
open Finset WorstPoint ReserveGrid PairAggregate StarNegative PairWindow PairCells
open StarIntervalTable (scan scan_sound)
open ADNarrow (Chart geometry)
open scoped BigOperators Classical
noncomputable section

variable {N n h w a b d g L R t : ℕ} {α p q β c : ℤ} {F : Family} {W : Block}
  {B : Finset ℕ} {M : ℕ → Bool} {D : Chart}

def Live (B : Finset ℕ) (d : ℕ) (M : ℕ → Bool) : Prop :=
  ∀ k, M k = true → 1 < k ∧ ¬ Blocked B (d*k)

def twins (k : ℕ) := k == 2

theorem live_twins (w : Witness F n c W) (room : g ≤ n) (ho : Witnessed F c B)
    (act : d*2 ∈ ADFront.mixed F c g) : Live B d twins := by
  intro k hk
  have eq : k = 2 := beq_iff_eq.mp hk
  subst k
  exact ⟨by decide,(mem_filter.mp (ADFront.mixed_live w room ho act)).2⟩

/-- For u,v ≥ 1 the short cell is (a+2−u,w−b+v−1). -/
def count (w h a b : ℕ) (M : ℕ → Bool) :=
  let s := a+b+h-w
  ADFinal.total (fun u => ADFinal.total (fun v =>
    if u+v ≤ s+1 ∧ M (Nat.gcd (a+1-u) (w-b+v)) = true then 1 else 0) s) s

private def indices (w h a b : ℕ) (M : ℕ → Bool) :=
  let s := a+b+h-w
  (Icc 1 s ×ˢ Icc 1 s).filter fun z =>
    z.1+z.2 ≤ s+1 ∧ M (Nat.gcd (a+1-z.1) (w-b+z.2)) = true

private theorem count_eq : count w h a b M = (indices w h a b M).card := by
  let s := a+b+h-w
  calc
    _ = ∑ z ∈ Icc 1 s ×ˢ Icc 1 s,
        if z.1+z.2 ≤ s+1 ∧ M (Nat.gcd (a+1-z.1) (w-b+z.2)) = true then
          (1 : ℕ) else 0 := by
      simp only [count,ADFinal.total_eq,sum_product,s]
    _ = _ := by simp only [sum_boole,Nat.cast_id,indices,s]

private def point (w a b : ℕ) (z : ℕ × ℕ) : Pair :=
  ((a:ℤ)+2-z.1,(w:ℤ)-b+z.2-1)

private theorem point_inj (w a b : ℕ) : Function.Injective (point w a b) := by
  intro x y eq
  have hx : (a:ℤ)+2-x.1 = (a:ℤ)+2-y.1 := congrArg Prod.fst eq
  have hy : (w:ℤ)-b+x.2-1 = (w:ℤ)-b+y.2-1 := congrArg Prod.snd eq
  exact Prod.ext (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem credit_gap (hm : 6 ≤ h) (ha : (a:ℤ)+1 ≤ p) (hb : q+(b:ℤ) ≤ w)
    (side : max a b + h ≤ w) (white : Live B d M) :
    count w h a b M + (creditsAt p q h B d).card ≤ (shortCells p q h).card := by
  have sub : creditsAt p q h B d ⊆ shortCells p q h := filter_subset ..
  rw [← card_sdiff_add_card_eq_card sub,count_eq]
  refine Nat.add_le_add_right (count_inj (point w a b) ?_
    (fun _ _ _ _ e => point_inj w a b e)) _
  intro z hz
  unfold indices at hz
  obtain ⟨box,diag,allow⟩ := mem_filter.mp hz
  obtain ⟨hu,hv⟩ := mem_product.mp box
  obtain ⟨u1,u2⟩ := mem_Icc.mp hu
  obtain ⟨v1,v2⟩ := mem_Icc.mp hv
  obtain ⟨large,free⟩ := white _ allow
  let e := point w a b z
  have x : e.1 = (a:ℤ)+2-z.1 := rfl
  have y : e.2 = (w:ℤ)-b+z.2-1 := rfl
  have ge : Int.gcd (e.1-1) (e.2+1) = Nat.gcd (a+1-z.1) (w-b+z.2) := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs]
    congr 1 <;> omega
  have exc : e ≠ (3,5) := by
    intro he
    have h5 : e.2 = 5 := congrArg Prod.snd he
    omega
  change e ∈ shortCells p q h \ creditsAt p q h B d
  refine mem_sdiff.mpr ⟨mem_short.mpr ⟨by omega,by omega,by omega,by omega⟩,?_⟩
  intro bad
  have credit : Credit B d e := (mem_filter.mp bad).2
  rw [Credit,ge] at credit
  rcases credit with prim|blocked|special
  · exact large.ne' prim
  · exact free blocked
  · exact exc special

/-- Recover the full deduction from the certified uncorrected price
by evaluating the auxiliary zero-height window. -/
theorem discounted (ready : ADCommonPrice.Ready D N) (win : Feasible h R α p q β p)
    (hw : L+R ≤ N) :
    corrected 115 h d L B α p q β p ≤ (D.upper (p-α).toNat (β-q).toNat : ℤ) -
      (115*((shortCells p q h).card : ℤ) - 100*((creditsAt p q h B d).card : ℤ)) := by
  have mid := win.middle
  have low := win.lower
  have high := win.upper
  have empty : Feasible 0 R α p q β p :=
    ⟨win.pos,low,win.reach,mid,high,win.bound,by omega,by omega⟩
  have h0 : (shortCells p q 0).card = 0 := by
    rw [StarLow.short_count, StarLow.shorts, show (p+((0:ℕ):ℤ)-1-q).toNat = 0 by omega]
    decide
  have no : (creditsAt p q 0 B d).card ≤ (shortCells p q 0).card :=
    card_le_card (filter_subset ..)
  have base := ADCommonPrice.certified (d := d) (B := B)
    (t := D.upper (p-α).toNat (β-q).toNat) ready empty hw (by omega)
  unfold corrected awayTerm at base ⊢
  omega

def test (D : Chart) (w h : ℕ) (M : ℕ → Bool) (t a b : ℕ) : Bool :=
  if max a b + h ≤ w then
    let coarse := t + 15*UnequalHigh.pairCount (a+b-(w-h)+1)
    decide (D.upper a b ≤ coarse) ||
      decide (D.upper a b ≤ coarse + 100*count w h a b M)
  else true

def check (D : Chart) (w h : ℕ) (M : ℕ → Bool) (t : ℕ) :=
  scan (fun a => scan (test D w h M t a) (w-a)) w

theorem cost (pass : check D w h M t = true) (span : a+b+1 ≤ w)
    (side : max a b + h ≤ w) :
    D.upper a b ≤ t + 15*(a+b-(w-h)+1).choose 2 + 100*count w h a b M := by
  unfold check at pass
  have row := scan_sound pass (show a < w by omega)
  have here := scan_sound row (show b < w-a by omega)
  simp only [test,ite_eq_left side,Bool.or_eq_true,decide_eq_true_eq,UnequalHigh.pair_eq] at here
  omega

theorem corrected_bound (ready : ADCommonPrice.Ready D N)
    (win : Feasible h R α p q β p) (hm : 6 ≤ h) (hw : L+R ≤ w) (width : w ≤ N)
    (white : Live B d M) (pass : check D w h M t = true) :
    corrected 115 h d L B α p q β p ≤ (t : ℤ) := by
  obtain ⟨span,side,triangle⟩ := geometry win (show R ≤ w by omega)
  have base := discounted (B := B) (d := d) ready win (hw.trans width)
  have net := cost pass span side
  have low := win.pos
  have first := win.lower
  have high := win.upper
  have last := win.bound
  have gap := credit_gap (p := p) (q := q) hm (by omega) (by omega) side white
  omega

theorem slotFront (w : Witness F n c W) (hr : Right F c) (hm : 6 ≤ W.card)
    (B : Finset ℕ) (act : d ∈ ADFront.mixed F c g)
    (ready : ADCommonPrice.Ready D N) (width : (n-1)/d ≤ N) (white : Live B d M)
    (pass : check D ((n-1)/d) W.card M t = true) :
    ADFront.Slot (fun _ => 0) F n c B g d t := by
  obtain ⟨hd,ha,hv⟩ := mem_filter.mp act
  obtain ⟨hd1,_⟩ := mem_Icc.mp hd
  obtain ⟨α,p,q,β,l,r,window,_,feasible,price⟩ :=
    aligned_window w.good w.inside w.point hd1 ha hr (card_pos.mp hv) w.lower
      (by decide : 100 ≤ 115) B
  have hs := mixed_slot w.good w.inside w.point hd1 ha window l r
  have hp := price.trans
    (corrected_bound ready feasible hm (StarWidths.room w.point d) width white pass)
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left act,countAt]
  unfold contribution PairCells.rowsAt at hp
  omega

theorem slot (w : Witness F n c W) (hr : Right F c) (hm : 6 ≤ W.card)
    (B : Finset ℕ) (act : d ∈ StarEarly.active F c)
    (ready : ADCommonPrice.Ready D N) (width : (n-1)/d ≤ N) (white : Live B d M)
    (pass : check D ((n-1)/d) W.card M t = true) :
    ADMultiCharge.SlotAt (fun _ => 0) F n c B d t := by
  have act6 : d ∈ ADFront.mixed F c 6 := act
  obtain ⟨S,sub,label,hp⟩ := slotFront w hr hm B act6 ready width white pass
  refine ⟨S,sub,label,?_⟩
  rw [ite_eq_left act6] at hp
  rwa [ite_eq_left act]

end
end Conjectures.Erdos272.Middle.ADShortParity
