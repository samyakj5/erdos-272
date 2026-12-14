module

public import Conjectures.Erdos272.ReserveGridBasic

/-! Primitive pairs and the two extremal traces of a trapped set. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

structure Trap (G : Pool) (α p q β : ℤ) (T : Block) : Prop where
  zero : 0 ∈ T
  meets : ∀ e ∈ G, AP (T ∩ Icc e.1 e.2)
  witness : ∃ x ∈ T, ∃ y ∈ T, 0 < x ∧ x < y ∧ Int.gcd x y = 1 ∧ ¬ Spans T 0 x y
  guard : ∀ x ∈ T, ∀ y ∈ T, 0 < x → x < y → Int.gcd x y = 1 →
    ¬ Spans T 0 x y → (x,y) ∈ reserved G α p q β

theorem Trap.info (t : Trap G α p q β T) (a : Window G α p q β)
    (hx : x ∈ T) (hy : y ∈ T) (xp : 0 < x) (xy : x < y)
    (hg : Int.gcd x y = 1) (hn : ¬ Spans T 0 x y) :
    Active α p q β x ∧ Active α p q β y ∧ ¬ Transversal G x y :=
  (a.mem_reserved.mp (t.guard x hx y hy xp xy hg hn)).2.2

theorem Trap.left (t : Trap G α p q β T) (a : Window G α p q β) :
    AP (T ∩ Icc α q) := by
  obtain ⟨e,he,he'⟩ := a.first
  obtain ⟨f,hf,hf'⟩ := a.finish
  have hs := mem_rect.mp (a.cells he)
  have ht := mem_rect.mp (a.cells hf)
  have h1 : T ∩ Icc α q = T ∩ Icc e.1 e.2 ∩ Icc α q := by
    ext i
    simp only [mem_inter,mem_Icc]
    grind
  have hm := a.lower.trans a.middle
  rw [h1]
  apply (t.meets e he).inter (ap_Icc hm).ap
  rw [← h1]
  obtain ⟨z,hz⟩ := (t.meets f hf).ne
  obtain ⟨zt,zf⟩ := mem_inter.mp hz
  rw [mem_Icc] at zf
  exact ⟨z,mem_inter.mpr ⟨zt,mem_Icc.mpr (by omega)⟩⟩

theorem Trap.right (t : Trap G α p q β T) (a : Window G α p q β) :
    AP (T ∩ Icc p β) := by
  obtain ⟨e,he,he'⟩ := a.last
  obtain ⟨f,hf,hf'⟩ := a.start
  have hs := mem_rect.mp (a.cells he)
  have ht := mem_rect.mp (a.cells hf)
  have h1 : T ∩ Icc p β = T ∩ Icc e.1 e.2 ∩ Icc p β := by
    ext i
    simp only [mem_inter,mem_Icc]
    grind
  rw [h1]
  apply (t.meets e he).inter (ap_Icc (a.middle.trans a.upper)).ap
  rw [← h1]
  obtain ⟨z,hz⟩ := (t.meets f hf).ne
  obtain ⟨zt,zf⟩ := mem_inter.mp hz
  rw [mem_Icc] at zf
  exact ⟨z,mem_inter.mpr ⟨zt,mem_Icc.mpr (by omega)⟩⟩

theorem gcd_adjacent (L : Line U d) (hx : x ∈ U) (hy : y ∈ U)
    (hg : Int.gcd x y = 1) (hu : u ∈ U) (huv : v-u = d) :
    Int.gcd u v = 1 := by
  have h₁ := Int.gcd_dvd_left u v
  have h₂ := Int.gcd_dvd_right u v
  have h₃ := dvd_sub h₂ h₁
  rw [huv] at h₃
  have mem (z : ℤ) (hz : z ∈ U) : (Int.gcd u v : ℤ) ∣ z := by
    simpa using dvd_add (dvd_trans h₃ (L.divides hu hz)) h₁
  exact Nat.dvd_one.mp (hg ▸ Int.dvd_gcd (mem x hx) (mem y hy))

theorem span_full (hs : Spans T 0 x y) (hg : Int.gcd x y = 1) :
    Icc 0 y ⊆ T := by
  obtain ⟨U,sub,⟨d,L⟩,hz,hx,hy⟩ := hs
  have hd : d = 1 := by
    have h1 := Int.dvd_gcd (L.divides hz hx) (L.divides hz hy)
    simpa only [sub_zero,hg,Nat.dvd_one] using h1
  subst d
  intro z hz'
  obtain ⟨h1,h2⟩ := mem_Icc.mp hz'
  exact sub (L.fills hz hy h1 h2 (by simp))

theorem full_span (hs : Icc 0 y ⊆ T) (xp : 0 < x) (xy : x < y) :
    Spans T 0 x y :=
  ((ap_Icc (show 0 ≤ y by omega)).ap.spans (mem_Icc.mpr (by omega))
    (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega))).mono hs

theorem Trap.central_forces (t : Trap G α p q β T) (a : Window G α p q β)
    {i j : ℤ} (hi : 0 < i) (L : AP (T ∩ Icc i j))
    (hx : x ∈ T ∩ Icc i j) (hy : y ∈ T ∩ Icc i j)
    (hg : Int.gcd x y = 1) (xy : x < y)
    (hz : z ∈ T ∩ Icc i j) (zp : p ≤ z) (zq : z ≤ q) : Spans T 0 x y := by
  let U := T ∩ Icc i j
  obtain ⟨d,D⟩ := L
  have dp := D.pos
  have b (w : ℤ) (hw : w ∈ U) : 0 < w :=
    hi.trans_le (mem_Icc.mp (mem_inter.mp hw).2).1
  have zz : ¬ Active α p q β z := by unfold Active; omega
  have xt := (mem_inter.mp hx).1
  have yt := (mem_inter.mp hy).1
  have zt := (mem_inter.mp hz).1
  have zL := (mem_Icc.mp (mem_inter.mp hz).2).1
  have yR := (mem_Icc.mp (mem_inter.mp hy).2).2
  apply full_span _ (b x hx) xy
  by_cases hzy : y ≤ z
  · have hw := D.prev hx hz (show x < z by omega)
    have hg' := gcd_adjacent D hx hy hg hw (show z-(z-(d:ℤ)) = d by omega)
    have hsp : Spans T 0 (z-d) z := by
      by_contra hn
      exact zz (t.info a (mem_inter.mp hw).1 zt (b _ hw) (by omega) hg' hn).2.1
    exact Subset.trans (Icc_subset_Icc le_rfl hzy) (span_full hsp hg')
  · have hw := D.next hz hy (by omega)
    have hg' := gcd_adjacent D hx hy hg hz (show z+(d:ℤ)-z = d by omega)
    have hsp : Spans T 0 z (z+d) := by
      by_contra hn
      exact zz (t.info a zt (mem_inter.mp hw).1 (b _ hz) (by omega) hg' hn).1
    have hfull := span_full hsp hg'
    have z0 := b _ hz
    have h1 : z+1 ∈ U :=
      mem_inter.mpr ⟨hfull (mem_Icc.mpr (by omega)),mem_Icc.mpr (by omega)⟩
    have := D.sep hz h1 (by omega)
    have : d = 1 := by omega
    subst d
    intro w hwm
    obtain ⟨w0,wy⟩ := mem_Icc.mp hwm
    rcases le_total w z with wz | zw
    · exact hfull (mem_Icc.mpr (by omega))
    · exact (mem_inter.mp (D.fills hz hy zw wy (by simp))).1

theorem Trap.central (t : Trap G α p q β T) (a : Window G α p q β)
    (hz : z ∈ T) (zp : p ≤ z) (zq : z ≤ q) :
    ∃ x ∈ T, ∃ y ∈ T, Cross α p q β x y ∧ ¬ Spans T 0 x y ∧
        ¬ Transversal G x y ∧ ¬ AP (T ∩ Icc x y) := by
  obtain ⟨x,hx,y,hy,xp,xy,hg,hn⟩ := t.witness
  obtain ⟨ax,ay,nt⟩ := t.info a hx hy xp xy hg hn
  have al := a.lower
  have aq := a.upper
  unfold Active at ax ay
  have yp : q < y := by
    by_contra! h
    apply hn (t.central_forces a a.pos (t.left a)
      (mem_inter.mpr ⟨hx,mem_Icc.mpr (by omega)⟩)
      (mem_inter.mpr ⟨hy,mem_Icc.mpr (by omega)⟩) hg xy
      (mem_inter.mpr ⟨hz,mem_Icc.mpr (by omega)⟩) zp zq)
  have xp' : x < p := by
    by_contra! h
    apply hn (t.central_forces a (a.pos.trans_le al) (t.right a)
      (mem_inter.mpr ⟨hx,mem_Icc.mpr (by omega)⟩)
      (mem_inter.mpr ⟨hy,mem_Icc.mpr (by omega)⟩) hg xy
      (mem_inter.mpr ⟨hz,mem_Icc.mpr (by omega)⟩) zp zq)
  refine ⟨x,hx,y,hy,by unfold Cross; omega,hn,nt,?_⟩
  intro h
  exact hn (t.central_forces a xp h
    (mem_inter.mpr ⟨hx,mem_Icc.mpr (by omega)⟩)
    (mem_inter.mpr ⟨hy,mem_Icc.mpr (by omega)⟩) hg xy
    (mem_inter.mpr ⟨hz,mem_Icc.mpr (by omega)⟩) zp zq)

end ReserveGrid

end
end Conjectures.Erdos272
