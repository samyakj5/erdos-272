module

public import Conjectures.Erdos272.Same

/-! A union bound for nonprimitive pairs with at least one point in a specified subinterval. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}

variable {l r m : ℕ} {P Q V : Pool} {u v : Pair}


def Segment (H : Block) : Prop := H.Nonempty → Line H 1

variable {H : Block} {a : ℕ}

theorem Scene.overlap_segment (h : Scene F n t c p B) (hb : step B = 1)
    (hd : 0 < d) (l r : ℕ) : Segment (overlap c d l r B) := by
  intro he
  refine ⟨Nat.one_pos,he,fun _ _ => by simp,?_⟩
  intro x y z hx hy h1 h2 _
  obtain ⟨hx',hx⟩ := mem_overlap.mp hx
  obtain ⟨hy',hy⟩ := mem_overlap.mp hy
  have hx0 : 0 < x := (pix_lt (c := c) hd).mp (by
    rw [pix_zero]; exact (h.on_right hb).trans_le (lo_le hx))
  rw [mem_marks] at hx' hy'
  exact mem_overlap.mpr ⟨mem_marks.mpr (by omega),h.line.fills hx hy
    ((pix_le hd).mpr h1) ((pix_le hd).mpr h2) (by rw [hb]; simp)⟩

theorem segment_mults (hh : Segment H) (ha : 0 < a) (l r : ℕ) :
    (H ∩ mults l r a).card ≤ H.card/a+1 := by
  by_cases hc : 1 ≤ (H ∩ mults l r a).card
  · have hn := (card_pos.mp hc).mono (inter_subset_left (s₁ := H) (s₂ := mults l r a))
    have h := residue_width (S := H ∩ mults l r a) (a := lo H) (b := hi H) ha
      (by
        intro x hx y hy
        exact dvd_sub (mem_filter.mp (mem_inter.mp hy).2).2 (mem_filter.mp (mem_inter.mp hx).2).2)
      (fun _ hx => ⟨lo_le (mem_inter.mp hx).1,le_hi (mem_inter.mp hx).1⟩)
      (lo_le (hi_mem hn))
    rw [(hh hn).width,Nat.cast_one,mul_one] at h
    have hm : ((H ∩ mults l r a).card-1)*a ≤ H.card := by
      apply Int.ofNat_le.mp
      rw [Nat.cast_mul,Nat.cast_sub hc,Nat.cast_one]
      omega
    have := (Nat.le_div_iff_mul_le ha).mpr hm
    omega
  exact (show (H ∩ mults l r a).card ≤ 1 by omega).trans (Nat.succ_pos _)

theorem area_plus {w h x y : ℚ} (hx : x ≤ w) (hy : y ≤ h+1)
    (hw : 0 ≤ w) (hh : 0 ≤ h) (hn : 0 ≤ y) (hk : h ≤ w) :
    area x y ≤ area w h + w := by
  apply (area_first hn hx).trans
  rcases le_total y h with h'|h'
  · exact (area_mono h' hk).trans (le_add_of_nonneg_right hw)
  have h1 := mul_le_mul_of_nonneg_left hy hw
  have h2 := pow_le_pow_left₀ hh h' 2
  unfold area; linarith only [h1,h2]

def touchedMults (l r : ℕ) (H : Block) (a : ℕ) :=
  touching (mults l r a) (H ∩ mults l r a)

theorem touchedMults_le (hh : Segment H) (hs : H ⊆ marks l r) (ha : 0 < a) :
    ((touchedMults l r H a).card:ℚ) ≤ area (l+r) H.card * wt a + ((l:ℚ)+r) / a := by
  have hx : ((mults l r a).card:ℚ) ≤ ((l:ℚ)+r)/a := by
    have hl := (div_floor (l+r) ha).1
    rw [Nat.cast_add] at hl
    exact (Nat.cast_le.mpr (mults_le' ha)).trans hl
  have hy : ((H ∩ mults l r a).card:ℚ) ≤ (H.card:ℚ)/a+1 := by
    have he : ((H ∩ mults l r a).card:ℚ) ≤ ((H.card/a:ℕ):ℚ)+1 := by
      exact_mod_cast segment_mults hh ha l r
    exact he.trans (add_le_add (div_floor _ ha).1 le_rfl)
  have ht : (H.card:ℚ) ≤ (l:ℚ)+r := by
    have he := card_le_card hs
    rw [marks_card] at he
    exact_mod_cast he
  have hn := area_plus hx hy (div_nonneg (by positivity) (Nat.cast_nonneg _))
    (div_nonneg (by positivity) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _))
  have he : area (((l:ℚ)+r)/a) ((H.card:ℚ)/a) = area (l+r) H.card * wt a := by
    simp only [wt,div_eq_mul_inv,one_mul]
    unfold area; ring
  rw [he] at hn
  unfold touchedMults
  rw [touching_count inter_subset_right]
  linarith only [hn,Nat.cast_nonneg (α:=ℚ) (H ∩ mults l r a).card]

theorem touched_bad (l r : ℕ) (H : Block) :
    (touching (marks l r) H \ prim l r).card ≤
      ∑ a ∈ sieve (l+r), (touchedMults l r H a).card := by
  apply count_cover
  intro u hu
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hu
  obtain ⟨hp,hh⟩ := mem_touching.mp ht
  obtain ⟨hx,hy,hl⟩ := mem_pairs.mp hp
  have hne : Int.gcd u.1 u.2 ≠ 1 := fun he => hn (mem_prim.mpr ⟨hx,hy,hl,he⟩)
  obtain ⟨a,ha,hd⟩ := Nat.exists_prime_and_dvd hne
  rw [Int.gcd_eq_natAbs_gcd_natAbs] at hd
  have hd1 := dvd_trans hd (Nat.gcd_dvd_left _ _)
  have hd2 := dvd_trans hd (Nat.gcd_dvd_right _ _)
  have h1 : u.1 ∈ mults l r a := mem_filter.mpr ⟨hx,Int.natCast_dvd.mpr hd1⟩
  have h2 : u.2 ∈ mults l r a := mem_filter.mpr ⟨hy,Int.natCast_dvd.mpr hd2⟩
  have hv := marks_bounds hx
  exact ⟨a,prime_sieve ha ((Nat.le_of_dvd hv.1 hd1).trans hv.2),mem_touching.mpr
    ⟨mem_pairs.mpr ⟨h1,h2,hl⟩,hh.imp (fun h => mem_inter.mpr ⟨h,h1⟩)
      (fun h => mem_inter.mpr ⟨h,h2⟩)⟩⟩

end
end Conjectures.Erdos272
