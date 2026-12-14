module

public import Conjectures.Erdos272.Safe

/-! A common middle interval and the exclusive points of each member avoiding the centre. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {B C : Block}

structure Dense (F : Family) (n k : ℕ) (c : ℤ) : Prop extends Band n k c where
  inside : Inside n F
  middle : ∀ ⦃B⦄, B ∈ avoids F c → middleBand n k ⊆ B
  cuts : ∀ ⦃B⦄, B ∈ avoids F c → ∀ ⦃C⦄, C ∈ avoids F c → B ≠ C → Line (B ∩ C) 1

/-- Take the last hole at the left and the first hole at the right.
The sentinel n+1 lets an interval reach the last point. -/
def Lend (k : ℕ) (B : Block) := hi (board k \ B)
def Rend (n k : ℕ) (B : Block) :=
  lo (insert ((n:ℤ)+1) (Icc ((n:ℤ)-k+1) (n:ℤ) \ B))
def trunk (n k : ℕ) (B : Block) : Block := Ioo (Lend k B) (Rend n k B)
def extra (n k : ℕ) (B : Block) : Block := B \ trunk n k B

theorem Dense.left_end (h : Dense F n k c) (hb : B ∈ avoids F c) :
    c ≤ Lend k B ∧ Lend k B ≤ k ∧ Lend k B ∉ B := by
  have hc : c ∈ board k \ B := mem_sdiff.mpr ⟨mem_board.mpr ⟨h.low,h.edge⟩,(mem_avoids.mp hb).2⟩
  have hl : Lend k B ∈ board k \ B := hi_mem ⟨_,hc⟩
  exact ⟨le_hi hc,(mem_board.mp (mem_sdiff.mp hl).1).2,(mem_sdiff.mp hl).2⟩

theorem Dense.right_end (h : Dense F n k c) (hb : B ∈ avoids F c) :
    (n:ℤ)-k < Rend n k B ∧ Rend n k B ≤ (n:ℤ)+1 ∧ Rend n k B ∉ B := by
  have hx : Rend n k B ∈ insert ((n:ℤ)+1) (Icc ((n:ℤ)-k+1) (n:ℤ) \ B) :=
    lo_mem ⟨_,mem_insert_self ..⟩
  simp only [mem_insert,mem_sdiff,mem_Icc] at hx
  have hy : (n:ℤ)+1 ∉ B := fun e => by
    have := mem_board.mp (h.inside (avoids_sub _ _ hb) e)
    omega
  rcases hx with he|he
  · rw [he]; exact ⟨by omega,le_rfl,hy⟩
  · exact ⟨by omega,by omega,he.2⟩

theorem Dense.trunk_sub (h : Dense F n k c) (hb : B ∈ avoids F c) :
    trunk n k B ⊆ B := by
  intro x hx
  obtain ⟨hl,hr⟩ := mem_Ioo.mp hx
  have h1 := h.left_end hb
  have h2 := h.right_end hb
  have h3 := h.low
  by_contra hn
  by_cases ht : x ≤ k
  · have he : x ∈ board k \ B := mem_sdiff.mpr ⟨mem_board.mpr (by omega),hn⟩
    exact hl.not_ge (le_hi he)
  by_cases hu : x ≤ (n:ℤ)-k
  · exact hn (h.middle hb (mem_middleBand.mpr (by omega)))
  have he : x ∈ insert ((n:ℤ)+1) (Icc ((n:ℤ)-k+1) (n:ℤ) \ B) :=
    mem_insert_of_mem (mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),hn⟩)
  exact hr.not_ge (lo_le he)

theorem Dense.common (h : Dense F n k c) (hb : B ∈ avoids F c) (ht : C ∈ avoids F c)
    (hne : B ≠ C) (hx : x ∈ B) (hy : x ∈ C) : x ∈ trunk n k B := by
  have hh := h.cuts hb ht hne
  have h1 := h.left_end hb
  have h2 := h.right_end hb
  have h3 := h.room
  have h4 := h.pos
  have h5 : (k:ℤ)+1 ∈ middleBand n k := mem_middleBand.mpr (by omega)
  have hc : (k:ℤ)+1 ∈ B ∩ C := mem_inter.mpr ⟨h.middle hb h5,h.middle ht h5⟩
  have hm : x ∈ B ∩ C := mem_inter.mpr ⟨hx,hy⟩
  apply mem_Ioo.mpr
  constructor
  · by_contra! hn
    exact h1.2.2 (mem_inter.mp (hh.fills hm hc hn (by omega) (by simp))).1
  · by_contra! hn
    exact h2.2.2 (mem_inter.mp (hh.fills hc hm (by omega) hn (by simp))).1

theorem Dense.exclusive (h : Dense F n k c) (hb : B ∈ avoids F c)
    (ht : C ∈ avoids F c) (hx : x ∈ extra n k B) (hy : x ∈ C) : B = C := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  by_contra he
  exact hn (h.common hb ht he hx hy)

theorem Dense.left_unique (h : Dense F n k c) (hb : B ∈ avoids F c)
    (ht : C ∈ avoids F c) (hl : x ≤ c) (hx : x ∈ B) (hy : x ∈ C) : B = C := by
  by_contra hn
  have hh := (mem_Ioo.mp (h.common hb ht hn hx hy)).1
  exact hh.not_ge (hl.trans (h.left_end hb).1)

theorem Dense.no_minus (h : Dense F n k c) (hf : Good F)
    (hs : 3 ≤ (avoids F c).card) (d : ℕ) : Minus c d ∉ F := by
  intro ht
  let m : Block := {c-2*d,c-d}
  have hh : (avoids F c).card ≤ m.card := by
    apply count_cert (fun B x => x ∈ B)
    · intro B hb
      have hn : B ≠ Minus c d := by
        intro he
        exact (mem_avoids.mp hb).2 (he ▸ (by simp [Minus] : c ∈ Minus c d))
      obtain ⟨x,hx,hx'⟩ := hf.meets (avoids_sub _ _ hb) ht hn
      have hc : x ≠ c := by rintro rfl; exact (mem_avoids.mp hb).2 hx
      refine ⟨x,?_,hx⟩
      simp only [Minus,m,mem_insert,mem_singleton] at hx' ⊢
      tauto
    · intro B hb C ht x hm hx hy
      apply h.left_unique hb ht _ hx hy
      simp only [m,mem_insert,mem_singleton] at hm
      omega
  have hm : m.card ≤ 2 := card_le_two
  omega

theorem Dense.no_credits (h : Dense F n k c) (hf : Good F)
    (hs : 3 ≤ (avoids F c).card) : credits F c n = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  exact fun d hd => h.no_minus hf hs d (mem_filter.mp hd).2.2

end
end Conjectures.Erdos272
