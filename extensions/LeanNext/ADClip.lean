module

public import LeanNext.ADHeight

/-! paper/tex/pairs.tex, Lemma lem:pairs-clipped, eq:pairs-volume.
Full order means that one row contains the complete interval between
the anchors. In that case no hole is possible anywhere in the class.
All rows then charge the exterior, whereas the interval itself is
already occupied. This excludes the largest full orders. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClip
open Finset WorstPoint CoverGraph PriceLink PairRay
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B : Block} {n k g t q m : ℕ} {c x y : ℤ}

theorem occupied_full (data : ClassData G x y k) (lt : x < y)
    (inside : Inside 149 G) (sh : Shared G) (full : (y-x).natAbs ∈ orders G x y) :
    G.card + 3*((y-x).natAbs+1) ≤ 3*(occupied G).card := by
  obtain ⟨_,S,hs,join⟩ := (mem_filter.mp full).2
  rw [Nat.div_self (show 0 < (y-x).natAbs by omega)] at join
  have gaps : ADSharp.gaps G x y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨ht,r,hole⟩ := mem_filter.mp ht
    exact ADSharp.forbidden data.good lt ht hs hole
      (subray join (one_dvd _) hole.dv (Nat.pos_of_dvd_of_pos hole.dv (by omega)))
  have charge := ADHeight.cover data lt sh
  rw [gaps,card_empty,zero_add] at charge
  let W := ((occupied G).erase x).erase y
  have hb : OffBoard G W x y :=
    fun T ht z hz zx zy => mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,row_sub ht hz⟩⟩
  have embed : board 149 ⊆ board 159 := by
    intro z hz
    have := mem_board.mp hz
    exact mem_board.mpr (by omega)
  have hw : W ⊆ board 159 := by
    intro z hz
    obtain ⟨T,ht,hz'⟩ := mem_biUnion.mp (mem_erase.mp (mem_erase.mp hz).2).2
    exact embed (inside ht hz')
  have hx := embed (inside hs (data.left hs))
  have hy := embed (inside hs (data.right hs))
  have hsize : W.card + 2 = (occupied G).card := by
    have h1 := row_sub hs (data.left hs)
    have h2 : y ∈ (occupied G).erase x := mem_erase.mpr ⟨data.ne.symm,row_sub hs (data.right hs)⟩
    have hn := card_pos.mpr (show ((occupied G).erase x).Nonempty from ⟨y,h2⟩)
    unfold W
    rw [card_erase_of_mem h2,card_erase_of_mem h1]
    rw [card_erase_of_mem h1] at hn
    omega
  have filled : Ioo x y ⊆ interior W x y := by
    intro z hz
    obtain ⟨a,b⟩ := mem_Ioo.mp hz
    obtain ⟨P,hP,line,xp,yp⟩ := join
    have hp : z ∈ P := line.fills xp yp a.le b.le (by simp)
    exact mem_filter.mpr ⟨hb S hs z (hP hp) a.ne' b.ne,a,b⟩
  have count := card_le_card filled
  rw [Int.card_Ioo] at count
  have regions := count_regions W lt
  have left := ADSharp.multiplicity data.good lt hb hw hx hy false
  have right := ADSharp.multiplicity data.good lt hb hw hx hy true
  omega

def total (g t q : ℕ) :=
  ∑ u ∈ g.divisors, if 60 ≤ g ∧ u = g then ADSharp.missing u
    else max (ADSharp.missing u) (ADHeight.value g t q u)

def Pass (t q m : ℕ) := ∀ g ∈ range 149, total g t q ≤ m
instance (t q m : ℕ) : Decidable (Pass t q m) := by unfold Pass; infer_instance

theorem combine (D : Finset ℕ) (sub : D ⊆ g.divisors) (skip : 60 ≤ g → g ∉ D)
    (t q : ℕ) :
    (∑ u ∈ g.divisors, if u ∈ D then 0 else ADSharp.missing u) +
      (∑ u ∈ D, ADHeight.value g t q u) ≤ total g t q := by
  have one (u : ℕ) (_ : u ∈ g.divisors) :
      (if u ∈ D then 0 else ADSharp.missing u) + (if u ∈ D then ADHeight.value g t q u else 0) ≤
        (if 60 ≤ g ∧ u = g then ADSharp.missing u
         else max (ADSharp.missing u) (ADHeight.value g t q u)) := by
    by_cases h : 60 ≤ g ∧ u = g
    · have absent : u ∉ D := h.2.symm ▸ skip h.1
      rw [ite_eq_right absent,ite_eq_right absent,ite_eq_left h,Nat.add_zero]
    rw [ite_eq_right h]
    split <;> omega
  have h := sum_le_sum one
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub] at h
  exact h

theorem bounded (data : ClassData G x y k) (lt : x < y) (inside : Inside 149 G)
    (sh : Shared G) (ne : G.Nonempty)
    (skip : 60 ≤ (y-x).natAbs → (y-x).natAbs ∉ orders G x y) (pass : Pass t q m)
    (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) : G.card ≤ m := by
  obtain ⟨S,hs⟩ := ne
  have hx := inside hs (data.left hs)
  have hy := inside hs (data.right hs)
  have gap : (y-x).natAbs < 149 := by
    have := mem_board.mp hx
    have := mem_board.mp hy
    omega
  have two := Nat.add_le_add (ADHeight.outer data lt inside sh ht hq false)
    (ADHeight.outer data lt inside sh ht hq true)
  rw [← sum_add_distrib] at two
  have e := two.trans (sum_le_sum fun u _ => ADHeight.capacity lt hx hy t q u)
  have h := combine (g := (y-x).natAbs) (orders G x y) (filter_subset ..) skip t q
  exact (ADHeight.cover data lt sh).trans ((Nat.add_le_add (ADSharp.gaps_cost data.good lt) e).trans
    (h.trans (pass _ (mem_range.mpr gap))))

section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem start : Pass 0 150 32 := by decide +kernel
private theorem three : Pass 3 150 29 := by decide +kernel
private theorem five : Pass 5 150 24 := by decide +kernel
private theorem ten : ADHeight.Pass 10 24 21 := by decide +kernel
private theorem thirteen : ADHeight.Pass 13 21 19 := by decide +kernel
private theorem fifteen : ADHeight.Pass 15 11 12 := by decide +kernel

end

theorem check (k : ℕ) : CoreCheck 149 k (34-k) := by
  intro H a b lt inside data sh three_rows _ volume _ _
  have ne : H.Nonempty := card_pos.mp (by omega)
  have size : (occupied H).card ≤ k+150 := by
    have sub : occupied H ⊆ board 149 := by
      intro z hz
      obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp hz
      exact inside hs hz'
    have := card_le_card sub
    rw [card_board] at this
    omega
  have rowbound {T Q M : ℕ} (pass : ADHeight.Pass T Q M)
      (hT : T+(occupied H).card+1 ≤ 2*k ∨ T = 0)
      (hQ : (occupied H).card ≤ k+Q) : H.card ≤ M :=
    ADHeight.bounded data lt inside sh ne pass hT hQ
  by_contra! bad
  by_cases high : 10+(occupied H).card+1 ≤ 2*k
  · have h10 := rowbound ADHeight.ten (Or.inl high) size
    have h10' := rowbound ten (Or.inl high) (by omega)
    by_cases ha : 13+(occupied H).card+1 ≤ 2*k
    case neg => omega
    have h13 := rowbound thirteen (Or.inl ha) (by omega)
    by_cases hb : 15+(occupied H).card+1 ≤ 2*k
    case neg => omega
    have h15 := rowbound ADHeight.clipped (Or.inl hb) (by omega)
    have h15' := rowbound fifteen (Or.inl hb) (by omega)
    omega
  have skip : 60 ≤ (b-a).natAbs → (b-a).natAbs ∉ orders H a b := by
    intro hg full
    have ext := occupied_full data lt inside sh full
    have h0 := rowbound ADHeight.start (.inr rfl) size
    by_cases ha : 3+(occupied H).card+1 ≤ 2*k
    case neg => omega
    have h3 := rowbound ADHeight.three (.inl ha) size
    by_cases hb : 5+(occupied H).card+1 ≤ 2*k
    case neg => omega
    have h5 := rowbound ADHeight.five (.inl hb) size
    omega
  have h0 := bounded data lt inside sh ne skip start (.inr rfl) size
  by_cases ha : 3+(occupied H).card+1 ≤ 2*k
  case neg => omega
  have h3 := bounded data lt inside sh ne skip three (.inl ha) size
  by_cases hb : 5+(occupied H).card+1 ≤ 2*k
  case neg => omega
  have h5 := bounded data lt inside sh ne skip five (.inl hb) size
  omega

theorem cap (w : Witness F n c B) (hn : 17 ≤ B.card) (hu : n ≤ 149) :
    Price ((board n).erase c) (avoidRows F c) (n-(B.card-(34-B.card))) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w le_rfl hu (check B.card)
  rwa [show n-B.card+(34-B.card) = n-(B.card-(34-B.card)) by omega] at p

theorem exact_price (w : Witness F n c B) (hn : 34 ≤ B.card) (hu : n ≤ 149) :
    Price ((board n).erase c) (avoidRows F c) (n-B.card) := by
  have p := cap w (by omega) hu
  rwa [Nat.sub_eq_zero_of_le hn,Nat.sub_zero] at p

end
end Conjectures.Erdos272.Middle.ADClip
