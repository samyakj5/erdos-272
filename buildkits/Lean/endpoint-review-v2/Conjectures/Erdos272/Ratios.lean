module

public import Conjectures.Erdos272.Centre

/-! Private pairs with short ratios, and transitivity of spanning after their removal. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {t : ℕ} {p : Pair}
open scoped Classical

theorem Line.distance (h : Line S d) (hx : x ∈ S) (hy : y ∈ S) :
    (y-x).natAbs ≤ S.card*d := by
  have h1 := h.width_ge hx hy
  have h2 := h.width_ge hy hx
  have hh : (y-x).natAbs ≤ ((S.card:ℤ)-1)*d := by omega
  apply Int.ofNat_le.mp
  rw [Nat.cast_mul]
  exact hh.trans (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg d))

def Easy (c : ℤ) (k : ℕ) (x y : ℤ) : Prop :=
  ∃ d ∈ (x-c).natAbs.divisors, d ∣ (y-c).natAbs ∧ (y-c).natAbs ≤ k*d

theorem easy_of_path (hs : S.card ≤ k) (hx : x ≠ c) (hz : z ≠ c)
    (h1 : Spans S c x z) (h2 : Spans S c z y) :
    Easy c (k*k) x y := by
  obtain ⟨T,ht,⟨d,hd⟩,hc,hx',hz'⟩ := h1
  obtain ⟨U,hu,⟨e,he⟩,hc',hz'',hy⟩ := h2
  have hl := Nat.le_of_dvd (show 0 < (z-c).natAbs by omega)
    (Nat.lcm_dvd (Int.natCast_dvd.mp (hd.divides hc hz'))
      (Int.natCast_dvd.mp (he.divides hc' hz'')))
  have hv := (hl.trans (hd.distance hc hz')).trans
    (Nat.mul_le_mul_right d ((card_le_card ht).trans hs))
  have hg : e ≤ k * Nat.gcd d e := by
    apply Nat.le_of_mul_le_mul_left _ hd.pos
    rw [← Nat.gcd_mul_lcm]
    exact (Nat.mul_le_mul_left _ hv).trans (le_of_eq (by ring))
  refine ⟨Nat.gcd d e,Nat.mem_divisors.mpr
    ⟨dvd_trans (Nat.gcd_dvd_left ..) (Int.natCast_dvd.mp (hd.divides hc hx')),by omega⟩,
    dvd_trans (Nat.gcd_dvd_right ..) (Int.natCast_dvd.mp (he.divides hc' hy)),?_⟩
  rw [mul_assoc]
  exact (he.distance hc' hy).trans (Nat.mul_le_mul ((card_le_card hu).trans hs) hg)

def lowRatios (n : ℕ) (c : ℤ) (k : ℕ) : Pool :=
  (links c (board n)).filter fun p => Easy c k p.1 p.2

def ratioRow (c x : ℤ) (d k : ℕ) : Pool :=
  (Icc (-(k:ℤ)) (k:ℤ)).image fun i => (x,pix c d i)

theorem ratio_mem (h1 : d ∣ (y-c).natAbs) (hd : 0 < d) (h2 : (y-c).natAbs ≤ k*d) (x : ℤ) :
    (x,y) ∈ ratioRow c x d k := by
  obtain ⟨i,hi⟩ := Int.natCast_dvd.mpr h1
  rw [hi,Int.natAbs_mul,Int.natAbs_natCast,mul_comm] at h2
  have := Nat.le_of_mul_le_mul_right h2 hd
  exact mem_image.mpr ⟨i,mem_Icc.mpr (by omega),Prod.ext rfl (show pix c d i = y by
    unfold pix; omega)⟩

theorem ratio_count (hn : Size n t) (hc : c ∈ board n) :
    (lowRatios n c (t^80)).card ≤ 3*(n*t^81) := by
  let U := fun x : ℤ => (x-c).natAbs.divisors.biUnion (fun d => ratioRow c x d (t^80))
  have hs : (lowRatios n c (t^80)).card ≤ (board n).card * (t*(3*t^80)) := by
    apply count_cover_le U
    · intro p hp
      obtain ⟨hl,d,hd,h1,h2⟩ := mem_filter.mp hp
      exact ⟨p.1,(mem_links.mp hl).1,mem_biUnion.mpr
        ⟨d,hd,ratio_mem h1 (Nat.pos_of_mem_divisors hd) h2 _⟩⟩
    intro x hx
    have hx' : (x-c).natAbs ≤ n := by rw [mem_board] at hx hc; omega
    apply le_trans _ (Nat.mul_le_mul_right _ (hn.tau _ hx'))
    apply card_biUnion_le_card_mul
    intro d _
    apply card_image_le.trans
    rw [Int.card_Icc]
    have : 0 < t^80 := pow_pos hn.pos _
    omega
  rw [card_board] at hs
  exact hs.trans (le_of_eq (by ring))

def TransitiveAt (S : Block) (c : ℤ) : Prop :=
  ∀ ⦃x y z : ℤ⦄, x ≠ c → y ≠ c → z ≠ c → Spans S c x z → Spans S c z y → Spans S c x y

theorem nontransitive (hs : S.card ≤ t^40) (h : ¬ TransitiveAt S c) :
    ∃ p ∈ links c S, Easy c (t^80) p.1 p.2 ∧ ¬ Spans S c p.1 p.2 := by
  unfold TransitiveAt at h
  push Not at h
  obtain ⟨x,y,z,hx,hy,hz,h1,h2,hn⟩ := h
  have h0 : x ≠ y := by
    rintro rfl
    obtain ⟨U,hu,_,hc,hx',_⟩ := h1
    exact hn (span_repeat (hu hc) (hu hx'))
  have hx' : x ∈ S := by obtain ⟨U,hu,_,_,ha,_⟩ := h1; exact hu ha
  have hy' : y ∈ S := by obtain ⟨U,hu,_,_,_,ha⟩ := h2; exact hu ha
  rw [show t^80 = t^40*t^40 by rw [← pow_add]]
  rcases lt_or_gt_of_ne h0 with h|h
  · exact ⟨(x,y),mem_links.mpr ⟨hx',hy',hx,hy,h⟩,easy_of_path hs hx hz h1 h2,hn⟩
  exact ⟨(y,x),mem_links.mpr ⟨hy',hx',hy,hx,h⟩,easy_of_path hs hy hz h2.flip h1.flip,
    fun hh => hn hh.flip⟩

theorem TransitiveAt.partner (h : TransitiveAt S c) (hc : c ∈ S)
    (ha : ¬ AP S) (hne : x ≠ c) :
    ∃ z ∈ S, z ≠ c ∧ ¬ Spans S c x z := by
  obtain ⟨y,hy,hy',z,hz,hz',_,hn⟩ := private_pair hc ha
  by_cases hxy : Spans S c x y
  · exact ⟨z,hz,hz',fun h' => hn (h hy' hz' hne hxy.flip h')⟩
  exact ⟨y,hy,hy',hxy⟩

end
end Conjectures.Erdos272
