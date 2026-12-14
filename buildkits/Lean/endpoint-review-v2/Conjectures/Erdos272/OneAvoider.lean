module

public import Conjectures.Erdos272.Star

/-! An exact bound, for every n, when one set misses the common point of the rest. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {B : Block}
open scoped Classical

theorem count_incidence {α β : Type} {A : Finset α} {D : Finset β} {s t : ℕ}
    (R : α → β → Prop)
    (h : ∀ a ∈ A, s ≤ (D.filter (R a)).card)
    (k : ∀ b ∈ D, (A.filter (fun a => R a b)).card ≤ t) : A.card*s ≤ D.card*t := by
  have he : (∑ a ∈ A, (D.filter (R a)).card) =
      ∑ b ∈ D, (A.filter fun a => R a b).card := by
    have eq := sum_comm (s := A) (t := D) (f := fun a b => if R a b then (1:ℕ) else 0)
    simpa only [sum_boole,Nat.cast_id] using eq
  have hh := sum_le_sum h
  rw [he] at hh
  simpa using hh.trans (sum_le_sum k)

def holes (F : Family) (c : ℤ) (n : ℕ) : Block := board n \ available F c n

theorem holes_card (F : Family) (c : ℤ) (n : ℕ) :
    (holes F c n).card + (available F c n).card = n := by
  rw [holes,card_sdiff_add_card_eq_card (show available F c n ⊆ board n from filter_subset ..),
    card_board]

theorem hole_of_miss (hx : x ∈ board n) (hB : B ∈ avoids F c) (hm : x ∉ B) :
    x ∈ holes F c n := mem_sdiff.mpr ⟨hx,fun h => hm ((mem_available.mp h).2 B hB)⟩

theorem hole_sub (F : Family) (c : ℤ) (n : ℕ) : holes F c n ⊆ board n := sdiff_subset

theorem Window.gaps (hf : Good F) (hs : S ∈ F) (hw : Window S c d)
    (hB : B ∈ avoids F c) :
    ((c-2*d ∉ B ∧ c-d ∉ B) ∨ (c+d ∉ B ∧ c+2*d ∉ B)) ∨
    ((c-2*d ∉ B ∨ c-d ∉ B) ∧ (c+d ∉ B ∨ c+2*d ∉ B)) := by
  obtain ⟨hB,hn⟩ := mem_avoids.mp hB
  obtain ⟨hm2,hm1,hc,hp1,hp2⟩ := hw
  have hne : S ≠ B := fun h => hn (h ▸ hc)
  obtain ⟨e,he⟩ := hf hs hB hne
  have left (ha : c-2*d ∈ B) (hb : c-d ∈ B) : c+d ∉ B ∧ c+2*d ∉ B := by
    have hx : c-d ∈ S ∩ B := mem_inter.mpr ⟨hm1,hb⟩
    have k := he.divides (mem_inter.mpr ⟨hm2,ha⟩) hx
    rw [show c - d - (c - 2*d) = (d:ℤ) by ring] at k
    have h (x : ℤ) (h1 : x ∈ S) (h2 : c ≤ x) (h3 : x ∈ B) : False :=
      hn (mem_inter.mp (he.fills hx (mem_inter.mpr ⟨h1,h3⟩) (by omega) h2 (by simpa using k))).2
    exact ⟨h _ hp1 (by omega),h _ hp2 (by omega)⟩
  have right (ha : c+d ∈ B) (hb : c+2*d ∈ B) : c-2*d ∉ B ∧ c-d ∉ B := by
    have hy : c+d ∈ S ∩ B := mem_inter.mpr ⟨hp1,ha⟩
    have k := he.divides hy (mem_inter.mpr ⟨hp2,hb⟩)
    rw [show c + 2*d - (c + d) = (d:ℤ) by ring] at k
    have h (x : ℤ) (h1 : x ∈ S) (h2 : x ≤ c) (h3 : x ∈ B) : False := by
      have hx : x ∈ S ∩ B := mem_inter.mpr ⟨h1,h3⟩
      have hh : (e:ℤ) ∣ c-x := by
        simpa [show c + d - x - d = c-x by ring] using dvd_sub (he.divides hx hy) k
      exact hn (mem_inter.mp (he.fills hx hy h2 (by omega) hh)).2
    exact ⟨h _ hm2 (by omega),h _ hm1 (by omega)⟩
  tauto

def offset (c : ℤ) (d : ℕ) (x : ℤ) : Prop := (x-c).natAbs = d ∨ (x-c).natAbs = 2*d

theorem credit_gaps (hf : Good F) (hb : Inside n F) (hB : B ∈ avoids F c)
    (hd : d ∈ credits F c n) :
    2 ≤ (((holes F c n).erase c).filter (offset c d)).card := by
  obtain ⟨hm,⟨S,hs,hw⟩,_⟩ := mem_filter.mp hd
  have hp := (mem_Icc.mp hm).1
  have h (x : ℤ) (hx : x ∈ S) (ho : offset c d x) (hn : x ∉ B) :
      x ∈ ((holes F c n).erase c).filter (offset c d) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨by unfold offset at ho; omega,
      hole_of_miss (hb hs hx) hB hn⟩,ho⟩
  have h1 := h (c-2*d) hw.1 (by unfold offset; omega)
  have h2 := h (c-d) hw.2.1 (by unfold offset; omega)
  have h3 := h (c+d) hw.2.2.2.1 (by unfold offset; omega)
  have h4 := h (c+2*d) hw.2.2.2.2 (by unfold offset; omega)
  apply one_lt_card_iff.mpr
  rcases hw.gaps hf hs hB with ((⟨l,m⟩|⟨l,m⟩)|⟨l|l,m|m⟩)
  · exact ⟨_,_,h1 l,h2 m,by omega⟩
  · exact ⟨_,_,h3 l,h4 m,by omega⟩
  · exact ⟨_,_,h1 l,h3 m,by omega⟩
  · exact ⟨_,_,h1 l,h4 m,by omega⟩
  · exact ⟨_,_,h2 l,h3 m,by omega⟩
  · exact ⟨_,_,h2 l,h4 m,by omega⟩

theorem credits_deduct (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hB : B ∈ avoids F c) :
    (credits F c n).card+1 ≤ (holes F c n).card := by
  have h (x : ℤ) (_ : x ∈ (holes F c n).erase c) :
      ((credits F c n).filter fun d => offset c d x).card ≤ 2 := by
    have sub : ((credits F c n).filter fun d => offset c d x) ⊆
        {(x-c).natAbs,(x-c).natAbs/2} := by
      intro d hd
      have ho := (mem_filter.mp hd).2
      unfold offset at ho
      rw [mem_insert,mem_singleton]
      omega
    exact (card_le_card sub).trans card_le_two
  have he := count_incidence (offset c) (fun _ => credit_gaps hf hb hB) h
  have hh := hole_of_miss hc hB (mem_avoids.mp hB).2
  rw [card_erase_of_mem hh] at he
  have := card_pos.mpr (show (holes F c n).Nonempty from ⟨_,hh⟩)
  omega

theorem one_avoider_bound (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (h : (avoids F c).card = 1) :
    F.card ≤ n.choose 2 + 1 := by
  obtain ⟨B,hB⟩ := card_pos.mp (show 0 < (avoids F c).card by omega)
  have m := credits_deduct hf hb hc hB
  have t := rooted_pay hf hb (through_sub F c) (star_through F c)
  have u := split_through F c
  have v := holes_card F c n
  have w := base_decomp hc
  unfold base at w
  omega

end
end Conjectures.Erdos272
