module

public import Conjectures.Erdos272.ReserveGridAligned

/-! The rectangle of aligned regular avoiders and the rooted columns. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {n : ℕ} {F A : Family} {c : ℤ} {e f : Pair}

def visitors (F : Family) (c : ℤ) (d : ℕ) : Family := avoids (byStep (regular F) d) c
def roots (F : Family) (c : ℤ) (d : ℕ) : Family := through (byStep (regular F) d) c

theorem visitors_roots (F : Family) (c : ℤ) (d : ℕ) :
    (roots F c d).card + (visitors F c d).card = (byStep (regular F) d).card :=
  card_filter_add_card_filter_not _

theorem visitors_sub (F : Family) (c : ℤ) (d : ℕ) :
    visitors F c d ⊆ byStep (regular F) d := avoids_sub ..

theorem roots_sub (F : Family) (c : ℤ) (d : ℕ) :
    roots F c d ⊆ byStep (regular F) d := through_sub ..

theorem roots_slice (F : Family) (c : ℤ) (d : ℕ) : Slice (roots F c d) c d :=
  ⟨fun _ h => byStep_line (F := F) Subset.rfl (roots_sub _ _ _ h),
    fun _ h => (mem_through.mp h).2,
    fun _ h => (mem_regular.mp (byStep_sub _ _ (roots_sub _ _ _ h))).2.2⟩

theorem Aligned.card_visitors (ha : Aligned F c d) :
    (cells (visitors F c d) c d).card = (visitors F c d).card := by
  rw [cells,card_image_iff.mpr]
  intro S hs T ht he
  have h1 := visitors_sub _ _ _ hs
  have h2 := visitors_sub _ _ _ ht
  exact (ha S h1).inj (byStep_line Subset.rfl h1)
    (ha T h2) (byStep_line Subset.rfl h2) he

theorem Aligned.overlap (ha : Aligned F c d) (hf : Good F)
    (he : e ∈ cells (byStep (regular F) d) c d)
    (hf' : f ∈ cells (byStep (regular F) d) c d) : e.1 ≤ f.2 := by
  obtain ⟨S,hs,rfl⟩ := mem_image.mp he
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hf'
  have L := byStep_line (F := F) Subset.rfl hs
  have D := byStep_line (F := F) Subset.rfl ht
  obtain ⟨x,hx,hy⟩ := hf.hits (step_sub Subset.rfl d hs) (step_sub Subset.rfl d ht) L.ne
  exact (mem_Icc.mp ((ha S hs).meets L hx)).1.trans
    (mem_Icc.mp ((ha T ht).meets D hy)).2

theorem cells_mono {A B : Family} (c : ℤ) (d : ℕ) (h : A ⊆ B) :
    cells A c d ⊆ cells B c d := image_mono (cell c d) h

theorem Aligned.window (ha : Aligned F c d) (hf : Good F) (hr : Right F c)
    (hne : (visitors F c d).Nonempty) :
    ∃ α p q β, Window (cells (visitors F c d) c d) α p q β := by
  let G := cells (visitors F c d) c d
  have ng : G.Nonempty := hne.image _
  obtain ⟨x,hx,hα⟩ := exists_min_image G Prod.fst ng
  obtain ⟨y,hy,hp⟩ := exists_max_image G Prod.fst ng
  obtain ⟨z,hz,hq⟩ := exists_min_image G Prod.snd ng
  obtain ⟨w,hw,hβ⟩ := exists_max_image G Prod.snd ng
  have hs := cells_mono c d (visitors_sub F c d)
  refine ⟨x.1,y.1,z.2,w.2,?_,hα y hy,ha.overlap hf (hs hy) (hs hz),hβ z hz,?_,
    ⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,⟨z,hz,rfl⟩,⟨w,hw,rfl⟩⟩
  · obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
    obtain ⟨hS',hn⟩ := mem_avoids.mp hS
    obtain ⟨hS'',he⟩ := mem_byStep.mp hS'
    exact (ha S hS').positive (byStep_line Subset.rfl hS') (hr S hS''
      (by rw [he]; exact ha S hS') hn)
  · intro i hi
    exact mem_rect.mpr ⟨⟨hα i hi,hp i hi⟩,⟨hq i hi,hβ i hi⟩⟩

theorem Aligned.reach (ha : Aligned F c d) (hf : Good F)
    (hw : Window (cells (visitors F c d) c d) α p q β)
    (e : Pair) (he : e ∈ cells (roots F c d) c d) : p ≤ e.2 := by
  obtain ⟨t,ht,rfl⟩ := hw.start
  exact ha.overlap hf (cells_mono c d (visitors_sub F c d) ht)
    (cells_mono c d (roots_sub F c d) he)

theorem Aligned.width (ha : Aligned F c d) (hb : Inside n F) (hc : c ∈ board n)
    (hw : Window (cells (visitors F c d) c d) α p q β) : β*(d:ℤ) < n := by
  obtain ⟨t,ht,rfl⟩ := hw.last
  obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
  have hs := visitors_sub _ _ _ hS
  exact (ha S hs).in_cell (byStep_line Subset.rfl hs) (hb (step_sub Subset.rfl d hs)) hc

end ReserveGrid

end
end Conjectures.Erdos272
