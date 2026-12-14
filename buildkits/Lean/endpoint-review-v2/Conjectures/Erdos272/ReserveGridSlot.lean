module

public import Conjectures.Erdos272.ReserveGridWindow

/-! Opening a slot for the protected and reserved pairs of one aligned step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {n l r : ℕ} {F A : Family} {c : ℤ} {e f : Pair} {K : Pool}

open scoped Classical

def source (F : Family) (c : ℤ) : Family := crooked (through F c)

def Free (S : Block) (c : ℤ) (e : Pair) : Prop :=
  e ∈ links c S ∧ ¬ Spans S c e.1 e.2

structure Slot (n : ℕ) (F : Family) (c : ℤ) (d : ℕ) (K : Pool) (A : Family) : Prop where
  board : K ⊆ links c (Conjectures.Erdos272.board n)
  label : ∀ e ∈ K, spanStep c e = d
  captures : ∀ S ∈ source F c, (∃ e ∈ K, Free S c e) →
    (∀ e, Free S c e → spanStep c e = d → e ∈ K) → S ∈ A

theorem empty_slot (n : ℕ) (F : Family) (c : ℤ) (d : ℕ) :
    Slot n F c d ∅ ∅ :=
  ⟨empty_subset _,fun _ h => (notMem_empty _ h).elim,
    fun _ _ h => by simp only [notMem_empty, false_and, exists_false] at h⟩

@[simp] theorem mem_source : S ∈ source F c ↔ S ∈ F ∧ c ∈ S ∧ ¬ AP S := by
  simp only [source,mem_crooked,mem_through,and_assoc]

theorem Free.avoid (h : Free S c e) (hf : Good F) (hs : S ∈ source F c) :
    e ∉ used F c := by
  obtain ⟨hs,hc,hn⟩ := mem_source.mp hs
  exact no_use hf hs hc hn h.1 h.2

theorem bill_used (hd : 0 < d) (he : e ∈ bills (cells (roots F c d) c d) l r) :
    expandPair c d e ∈ used F c ∧ spanStep c (expandPair c d e) = d := by
  obtain ⟨h1,h2⟩ := mem_tokens.mp ((roots_slice F c d).lift hd he)
  have s : roots F c d ⊆ rootedAP F c := by
    intro S hs
    obtain ⟨ht,hc⟩ := mem_through.mp hs
    exact mem_through.mpr ⟨byStep_sub _ _ ht,hc⟩
  exact ⟨covered_mono c s h1,h2⟩

theorem used_board (hb : Inside n F) (c : ℤ) :
    used F c ⊆ links c (board n) := covered_sub _ (hb.sub (rooted_sub F c))

theorem pure_slot (hf : Good F) (hb : Inside n F) (c : ℤ)
    (hd : 0 < d) (l r : ℕ) :
    Slot n F c d ((bills (cells (roots F c d) c d) l r).image (expandPair c d)) ∅ := by
  have lift (e : Pair) (he : e ∈ (bills (cells (roots F c d) c d) l r).image
      (expandPair c d)) : e ∈ used F c ∧ spanStep c e = d := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact bill_used hd hx
  refine ⟨fun e he => used_board hb _ (lift e he).1, fun e he => (lift e he).2,?_⟩
  rintro S hs ⟨e,he,hf'⟩ _
  exact (hf'.avoid hf hs (lift e he).1).elim

theorem reserved_lift (ha : Aligned F c d) (hb : Inside n F) (hc : c ∈ board n)
    (hd : 0 < d) (hw : Window (cells (visitors F c d) c d) α p q β)
    (he : e ∈ reserved (cells (visitors F c d) c d) α p q β) :
    expandPair c d e ∈ links c (board n) ∧ spanStep c (expandPair c d e) = d := by
  obtain ⟨hlt,hg,ax,ay,-⟩ := hw.mem_reserved.mp he
  obtain ⟨f,hf,hf'⟩ := hw.last
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hf
  have hs' := visitors_sub _ _ _ hs
  have ht := (ha S hs').endpoints (byStep_line Subset.rfl hs')
  have hb' := (mem_board.mp (hb (step_sub Subset.rfl _ hs') (hi_mem
    (byStep_line Subset.rfl hs').ne))).2
  have mid := hw.middle
  have pos := hw.pos
  have low := hw.lower
  have high := hw.upper
  unfold Active at ax ay
  have h1 : c < pix c d e.1 := by
    simpa using ((pix_lt (c := c) hd).mpr (show 0 < e.1 by omega))
  have h2 := (pix_lt (c := c) hd).mpr hlt
  have h3 : pix c d e.2 ≤ n := by
    apply le_trans _ hb'
    rw [← ht.2,pix_le hd]
    omega
  have := mem_board.mp hc
  refine ⟨mem_links.mpr ?_,?_⟩
  · simp only [expandPair,mem_board]
    omega
  · simp [spanStep,expandPair,pix,Int.gcd_mul_left,hg]

def trapped (F : Family) (c : ℤ) (d : ℕ) (G : Pool) (α p q β : ℤ) : Family :=
  (source F c).filter fun S => Trap G α p q β (project c d S)

theorem trapped_le (hf : Good F) (hd : 0 < d) (hw : Window G α p q β) (c : ℤ) :
    (trapped F c d G α p q β).card ≤ (spare G α p q β).card := by
  have sub : trapped F c d G α p q β ⊆ source F c := filter_subset ..
  have ht : trapped F c d G α p q β ⊆ F := fun _ h => (mem_source.mp (sub h)).1
  have hs : Star (trapped F c d G α p q β) c := fun _ h => (mem_source.mp (sub h)).2.1
  exact hw.trap_le (project_private (hf.sub ht) hs hd) (fun _ h => (mem_filter.mp h).2)

def joint (F : Family) (c : ℤ) (d : ℕ) (α p q β : ℤ) (l r : ℕ) : Pool :=
  bills (cells (roots F c d) c d) l r ∪ reserved (cells (visitors F c d) c d) α p q β

theorem joint_reserved (hf : Good F) (hd : 0 < d) (hs : S ∈ source F c)
    (he : e ∈ (joint F c d α p q β l r).image (expandPair c d)) (h : Free S c e) :
    ∃ f ∈ reserved (cells (visitors F c d) c d) α p q β, expandPair c d f = e := by
  obtain ⟨f,hf',rfl⟩ := mem_image.mp he
  rcases mem_union.mp hf' with hb | hr
  · exact (h.avoid hf hs (bill_used hd hb).1).elim
  · exact ⟨f,hr,rfl⟩

theorem Free.project (hd : 0 < d) (hx : x ∈ ReserveGrid.project c d S)
    (hy : y ∈ ReserveGrid.project c d S) (xp : 0 < x) (xy : x < y)
    (hn : ¬ Spans (ReserveGrid.project c d S) 0 x y) :
    Free S c (expandPair c d (x,y)) := by
  have h1 : c < pix c d x := by simpa using (pix_lt (c := c) hd).mpr xp
  have h2 := (pix_lt (c := c) hd).mpr xy
  exact ⟨mem_links.mpr ⟨(mem_project hd).mp hx,(mem_project hd).mp hy,h1.ne',
    (h1.trans h2).ne',h2⟩,fun h => hn ((project_spans hd).mpr h)⟩

theorem mixed_slot (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hd : 0 < d) (ha : Aligned F c d) (hw : Window (cells (visitors F c d) c d) α p q β)
    (l r : ℕ) :
    Slot n F c d ((joint F c d α p q β l r).image (expandPair c d))
      (trapped F c d (cells (visitors F c d) c d) α p q β) := by
  have lift (e : Pair) (he : e ∈ (joint F c d α p q β l r).image (expandPair c d)) :
      e ∈ links c (board n) ∧ spanStep c e = d := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    rcases mem_union.mp hx with h | h
    · obtain ⟨h1,h2⟩ := bill_used hd h
      exact ⟨used_board hb _ h1,h2⟩
    · exact reserved_lift ha hb hc hd hw h
  refine ⟨fun e he => (lift e he).1,fun e he => (lift e he).2,?_⟩
  rintro S hs ⟨e,he,h⟩ hh
  obtain ⟨hsf,hsc,-⟩ := mem_source.mp hs
  refine mem_filter.mpr ⟨hs,(mem_project hd).mpr (by simpa using hsc),?_,?_,?_⟩
  · intro g hg
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hg
    obtain ⟨hB',hbc⟩ := mem_avoids.mp hB
    have hne : S ≠ B := fun eq => hbc (eq ▸ hsc)
    exact (ha B hB').project_inter (byStep_line Subset.rfl hB')
      (hf hsf (step_sub Subset.rfl _ hB') hne)
  · obtain ⟨f,hf',rfl⟩ := joint_reserved hf hd hs he h
    obtain ⟨lt,hg,ax,-⟩ := hw.mem_reserved.mp hf'
    have := hw.pos
    have := hw.lower
    have := hw.middle
    unfold Active at ax
    obtain ⟨hx,hy,-⟩ := mem_links.mp h.1
    exact ⟨f.1,(mem_project hd).mpr hx,f.2,(mem_project hd).mpr hy,by omega,lt,hg,
      fun sp => h.2 ((project_spans hd).mp sp)⟩
  · intro x hx y hy xp xy hg hn
    have fr := Free.project hd hx hy xp xy hn
    have step : spanStep c (expandPair c d (x,y)) = d := by
      simp [spanStep,expandPair,pix,Int.gcd_mul_left,hg]
    obtain ⟨f,hf',eq⟩ := joint_reserved hf hd hs (hh _ fr step) fr
    exact (pair_inj c hd eq) ▸ hf'

end ReserveGrid

end
end Conjectures.Erdos272
