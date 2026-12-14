module

public import Conjectures.Erdos272.HarborSmall
public import Conjectures.Erdos272.GramApply
public import Conjectures.Erdos272.PairRayFixed

/-! A direct estimate from the two overlapping witnesses at size six. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint
open scoped Classical
open PairRay.DescentArm ShortBound
variable {n : ℕ} {F : Family} {B Y : Block} {c u : ℤ}

set_option maxHeartbeats 2100000
set_option maxRecDepth 40000

private theorem gain_six : Gram.checkGain false 6 4800 400 50 = true := by decide +kernel

theorem Second.glen_six (h : Witness F n c B) (r : Second F c u Y)
    (hc : Gram.Wide F n Y.card) (hk : Y.card ≤ B.card) (hy : Y.card = 6) (hl : B.card ≤ 2*Y.card)
    (hn : 400 ≤ n) (hM : n ≤ 449) : F.card ≤ szabo n := by
  let G := mainRows F Y.card
  have hG : G ⊆ F := (filter_subset ..).trans (filter_subset ..)
  obtain ⟨a,hd⟩ := h.main_data (k:=Y.card)
  have price (x : ℤ) (T : Block) (hx : x ∉ T) (hh : ∀ S ∈ through G x, Hits T S) :
      (through G x).card ≤ T.card*n := by
    apply count_cover_le (fun y => through (through G x) y)
    · intro S hS
      obtain ⟨y,hy,hy'⟩ := hh S hS
      exact ⟨y,hy,mem_through.mpr ⟨hS,hy'⟩⟩
    intro y hy
    have hs := (through_sub (through G x) y).trans (through_sub G x)
    exact (PairRay.fixed_off_board (h.good.sub (hs.trans hG))
      (fun _ hS => (mem_through.mp (mem_through.mp hS).1).2)
      (star_through (through G x) y) (fun e => hx (e ▸ hy))
      (fun _ hS => hd.crooked (hs hS))
      (B:=board n) (fun _ hS _ hz _ _ => h.inside (hG (hs hS)) hz)).trans_eq (card_board n)
  have hw : (mainRows F Y.card).card ≤ 34*n := by
    obtain ⟨I,X,T,hi⟩ := hc
    obtain ⟨z,hz,hz'⟩ : ∃ z ∈ I, ∀ y ∈ I.erase z, y ≠ c := by
      by_cases hh : c ∈ I
      · exact ⟨c,hh,fun _ hy => (mem_erase.mp hy).1⟩
      obtain ⟨y,hy⟩ := card_pos.mp hi.positive
      exact ⟨y,hy,fun _ hy he => hh (he ▸ (mem_erase.mp hy).2)⟩
    have h₁ : (through G z).card ≤ 12*n := by
      obtain ⟨U,hU,hz,hsize⟩ := h.others z
      exact (price z U hz (fun _ hS => h.good.hits hU (hG (through_sub G z hS))
        (h.good.ne h.many hU))).trans (Nat.mul_le_mul_right _ (by omega))
    have h₂ : (G.filter (Hits (I.erase z))).card ≤ (I.card-1)*(6*n) := by
      rw [← card_erase_of_mem hz]
      apply count_cover_le (fun x => through G x)
      · intro S hS
        obtain ⟨hS,x,hx,hx'⟩ := mem_filter.mp hS
        exact ⟨x,hx,mem_through.mpr ⟨hS,hx'⟩⟩
      intro x hx
      obtain ⟨U,hU,hx,hsize⟩ := r.rest x (hz' x hx)
      exact (price x U hx (fun _ hS => h.good.hits hU (hG (through_sub G x hS))
        (h.good.ne h.many hU))).trans (Nat.mul_le_mul_right _ (by omega))
    have h₃ : (G.filter fun S => ¬Hits I S).card ≤ X.card*(T.card*n) := by
      let W := G.filter fun S => ¬Hits I S
      apply count_cover_le (fun x => through W x)
      · intro S hS
        obtain ⟨hg,he⟩ := mem_filter.mp hS
        obtain ⟨x,hx,hx'⟩ := (hi.hit S (hG hg) he).1
        exact ⟨x,hx,mem_through.mpr ⟨hS,hx'⟩⟩
      intro x hx
      apply count_cover_le (fun y => through (through W x) y)
      · intro S hS
        obtain ⟨hg,he⟩ := mem_filter.mp (mem_through.mp hS).1
        obtain ⟨y,hy,hy'⟩ := (hi.hit S (hG hg) he).2
        exact ⟨y,hy,mem_through.mpr ⟨hS,hy'⟩⟩
      intro y hy
      have hs : through (through W x) y ⊆ G :=
        ((through_sub ..).trans (through_sub ..)).trans (filter_subset ..)
      exact (PairRay.fixed_off_board (h.good.sub (hs.trans hG))
        (fun _ hS => (mem_through.mp (mem_through.mp hS).1).2)
        (star_through (through W x) y) (fun e => hi.diff x hx (e ▸ hy))
        (fun _ hS => hd.crooked (hs hS))
        (B:=board n) (fun _ hS _ hz _ _ => h.inside (hG (hs hS)) hz)).trans_eq (card_board n)
    have hall : G ⊆ through G z ∪ G.filter (Hits (I.erase z)) ∪ G.filter fun S => ¬ Hits I S := by
      intro S hS
      by_cases he : Hits I S
      · obtain ⟨y,hy,hy'⟩ := he
        apply mem_union_left
        by_cases hzy : y = z
        · exact mem_union_left _ (mem_through.mpr ⟨hS,hzy ▸ hy'⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨hS,y,mem_erase.mpr ⟨hzy,hy⟩,hy'⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hS,he⟩)
    have hc := (card_le_card hall).trans ((card_union_le ..).trans
      (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add h₁ h₂)) h₃))
    apply hc.trans
    rw [← mul_assoc,← mul_assoc,← add_mul,← add_mul]
    apply Nat.mul_le_mul_right
    have ha := hi.add
    have hb := hi.either
    have hx := hi.remaining
    have hp := hi.positive
    generalize I.card=i at *
    generalize T.card=t at *
    generalize X.card=x at *
    have ht : t ≤ 5 := by omega
    interval_cases t <;> omega
  have he := r.gram_large h (lift:=false) hc hk (by decide) (by omega) gain_six hn (by omega)
  simp only [GramCheck.level,Bool.false_eq_true,ite_false] at he
  have hh := sq_base n
  have hm := Nat.mul_le_mul_right n hn
  rw [← sq] at hm
  unfold szabo
  omega

end WorstPoint

end
end Conjectures.Erdos272
