module

public import Conjectures.Erdos272.MangroveCell

/-! Use the actual point that every short interval must contain. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace WorstPoint

variable {x y z a c u : ℤ} {d e k L M r v w n j i m : ℕ} {S T B Y : Block} {F G : Family}

def orbitBound (k A T : ℕ) := min (capacity k (A+T)) (4*((A+1)*(T+1)))

theorem centered_length {A T : ℕ} (h : Slice G c d) (hb : Inside n G) (hd : 0 < d)
    (hk : 1 ≤ k) (hl : ∀ S ∈ G, k ≤ S.card)
    (hc : (c-1).toNat/d ≤ A) (hc' : ((n:ℤ)-c).toNat/d ≤ T) :
    4*G.card ≤ orbitBound k A T := by
  by_cases hg : G.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hg]
  obtain ⟨l,r,hg⟩ := h.grid hg
  let U := cells G c d
  obtain ⟨hn,hn',_⟩ := h.bounds hb hg
  unfold pix at hn hn'
  have h0 : l ≤ A := by
    refine le_trans ((Nat.le_div_iff_mul_le hd).mpr ?_) hc
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul]
    have hw := Int.self_le_toNat (c-1)
    linarith
  have h1 : r ≤ T := by
    refine le_trans ((Nat.le_div_iff_mul_le hd).mpr ?_) hc'
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul]
    have hw := Int.self_le_toNat ((n:ℤ)-c)
    linarith
  have hw : l+r ≤ A+T := by omega
  refine le_min ?_ ?rect
  case rect =>
    have ha := card_le_card hg.cells
    rw [h.count,card_box] at ha
    apply Nat.mul_le_mul_left
    have hsize : l*r+(l+r)+1 = (l+1)*(r+1) := by ring
    rw [hsize] at ha
    exact ha.trans (Nat.mul_le_mul (by omega) (by omega))
  let D (i : ℕ) := U.filter fun p => p.2-p.1=(i:ℤ)
  have hu : U.card ≤ ∑ i ∈ Icc (k-1) (A+T), (D i).card := by
    apply count_cover
    intro p hp
    obtain ⟨h1,h2⟩ := mem_box.mp (hg.cells hp)
    obtain ⟨S,hs,he⟩ := mem_image.mp hp
    have hi := (h.line hs).cell_width (h.star hs)
    rw [he] at hi
    have hh := hl S hs
    exact ⟨S.card-1,mem_Icc.mpr (by omega),mem_filter.mpr ⟨hp,by omega⟩⟩
  have hcap (i : ℕ) (hi : i ∈ Icc (k-1) (A+T)) : (D i).card ≤ spanCount (A+T) i := by
    have inj (p : Pair) (hp : p ∈ D i) (q : Pair) (hq : q ∈ D i)
        (he : p.1=q.1) : p=q := by
      have h1 := (mem_filter.mp hp).2
      have h2 := (mem_filter.mp hq).2
      exact Prod.ext he (by omega)
    have h0 : (D i).card ≤ (Icc (-(i:ℤ)) 0).card := by
      apply count_inj Prod.fst _ inj
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      have := mem_box.mp (hg.cells hp)
      exact mem_Icc.mpr (by omega)
    have h1 : (D i).card ≤ (Icc (-(l:ℤ)) ((r:ℤ)-i)).card := by
      apply count_inj Prod.fst _ inj
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      have := mem_box.mp (hg.cells hp)
      exact mem_Icc.mpr (by omega)
    rw [Int.card_Icc] at h0 h1
    have := (mem_Icc.mp hi).2
    unfold spanCount
    omega
  unfold U at hu
  rw [h.count] at hu
  exact (Nat.mul_le_mul_left 4 (hu.trans (sum_le_sum hcap))).trans (interval_count hk _)



theorem center_step {A T : ℕ} (w : Witness F n c B) (hk : 2 ≤ k) (hd : 0 < d)
    (hh : n ≤ (B.card-1)*d)
    (hc : (c-1).toNat/d ≤ A) (hc' : ((n:ℤ)-c).toNat/d ≤ T) :
    4*(longProgressions F k d).card ≤ orbitBound k A T := by
  let V := longProgressions F k d
  have hs : V ⊆ byStep (regular F) d := filter_subset ..
  have hn : Inside n V := w.inside.sub (hs.trans (step_sub Subset.rfl d))
  have ha (S : Block) (hS : S ∈ V) : c ∈ S := by
    by_contra hmiss
    have ho := w.lower S (mem_avoids.mpr ⟨regular_sub F (mem_byStep.mp (hs hS)).1,hmiss⟩)
    have hm := Nat.mul_le_mul_right d (Nat.sub_le_sub_right ho 1)
    obtain ⟨hr,he⟩ := mem_byStep.mp (hs hS)
    have hv := ((mem_regular.mp hr).2.1.line.bounds (hn hS)).2.2
    rw [he] at hv
    omega
  have hl (S : Block) (hS : S ∈ V) := (mem_filter.mp hS).2
  have stepAll : Slice V c d := by
    refine ⟨?_,fun _ hS => ha _ hS,fun _ hS => (mem_regular.mp (mem_byStep.mp (hs hS)).1).2.2⟩
    intro S hS
    obtain ⟨hr,he⟩ := mem_byStep.mp (hs hS)
    rw [← he]
    exact (mem_regular.mp hr).2.1.line
  exact centered_length stepAll hn hd (by omega) hl hc hc'

end WorstPoint
end
end Conjectures.Erdos272

