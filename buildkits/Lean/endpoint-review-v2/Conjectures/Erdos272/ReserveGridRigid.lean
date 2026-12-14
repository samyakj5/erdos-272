module

public import Conjectures.Erdos272.ReserveGridGap

/-! The exceptional trace when every cross pair is spanned. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

private theorem gcd_half (h : v - 2*x = 1 ∨
    ((v-2*x = 2 ∨ v-2*x = 4) ∧ x = 2*(x/2)+1)) : Int.gcd x v = 1 := by
  apply Int.gcd_eq_one_iff.mpr
  intro c cx cv
  have hd := dvd_sub cv (dvd_mul_of_dvd_right cx 2)
  rcases h with he | ⟨he,hx⟩
  · rwa [he] at hd
  have h4 : c ∣ (4:ℤ) := by
    rcases he with h2 | h4
    · rw [h2] at hd
      exact dvd_trans hd (by decide)
    · rwa [h4] at hd
  have he : 1 = x*(2-x) + 4*(x/2)^2 := by
    generalize hq : x/2 = q at *
    rw [hx]
    ring
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_left cx _) (dvd_mul_of_dvd_left h4 _)

theorem coprime_in_middle (hh : 2 ≤ h) (hv : 3*h ≤ v) (ne : ¬ (h=2 ∧ v=6)) :
    ∃ i : ℤ, h ≤ i ∧ i ≤ v-h ∧ Int.gcd i v = 1 := by
  by_cases h1 : v % 2 = 1
  · exact ⟨v/2,by omega,by omega,gcd_half (Or.inl (by omega))⟩
  by_cases h2 : v % 4 = 0
  · exact ⟨v/2-1,by omega,by omega,gcd_half (Or.inr (by omega))⟩
  · exact ⟨v/2-2,by omega,by omega,gcd_half (Or.inr (by omega))⟩

theorem gcd_of_factor (hg : Int.gcd x y = 1) (hy : h ∣ y) :
    Int.gcd h x = 1 := by
  apply Int.gcd_eq_one_iff.mpr
  exact fun _ hh hx => Int.gcd_eq_one_iff.mp hg _ hx (dvd_trans hh hy)

theorem Gap.step_le (g : Gap T u v) (sp : Spans T 0 w v) (wp : 0 < w) (wu : w ≤ u) :
    v-u ≤ w := by
  obtain ⟨U,sub,⟨d,L⟩,h0,hw,hv⟩ := sp
  have gp := g.pos
  have gw := g.wide
  have dp := L.pos
  have h1 := L.sep h0 hw wp
  have h2 := g.skips _ (sub (L.prev h0 hv (by omega)))
  omega

def AllSpanned (T : Block) (α p q β : ℤ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, Cross α p q β x y → Spans T 0 x y

theorem Trap.no_one (t : Trap G α p q β T) (a : Window G α p q β)
    (g : Gap T u v) (c : Cross α p q β u v) (all : AllSpanned T α p q β) :
    1 ∉ T := by
  intro h1
  have hv : 1 < v := by have := g.wide; have := g.pos; omega
  have hg : Int.gcd 1 v = 1 := by simp
  have hn : ¬ Spans T 0 1 v := fun s => g.no_primitive_span le_rfl s hg
  have h := (t.info a h1 g.right (by decide) hv hg hn).1
  have := a.middle
  unfold Active at h
  unfold Cross at c
  have := g.pos
  exact hn (all _ h1 _ g.right (by unfold Cross; omega))

theorem Trap.no_right_primitive (t : Trap G α p q β T) (a : Window G α p q β)
    (g : Gap T u v) (c : Cross α p q β u v) (all : AllSpanned T α p q β)
    (r : Ray T (v-u) v) (du : (v-u) ∣ u)
    (hx : x ∈ T ∩ Icc p β) (hy : y ∈ T ∩ Icc p β) (xy : x < y)
    (hg : Int.gcd x y = 1) : False := by
  have ap := t.right a
  have hmid := a.middle
  have cp := c
  unfold Cross at cp
  have xv := g.skips _ (mem_inter.mp hx).1
  have xi := mem_Icc.mp (mem_inter.mp hx).2
  have vy : v < y := by omega
  have hv : v ∈ T ∩ Icc p β := mem_inter.mpr ⟨g.right,mem_Icc.mpr (by omega)⟩
  obtain ⟨d,D⟩ := ap
  have ht := (mem_inter.mp (D.next hv hy vy)).1
  have hp := gcd_adjacent D hx hy hg hv (show v+(d:ℤ)-v = d by omega)
  have hprim := gcd_of_factor ((Int.gcd_comm _ _).trans hp) r.div
  have hh := r.pos
  have dp := D.pos
  have uh := Int.le_of_dvd g.pos du
  have hr := r.mem _ hh.le r.hi (dvd_refl _)
  have hn : ¬ Spans T 0 (v-u) (v+d) := fun s =>
    g.no_primitive_span (by omega) s hprim
  obtain ⟨ax,ay,-⟩ := t.info a hr ht hh (by omega) hprim hn
  unfold Active at ax ay
  exact hn (all _ hr _ ht (by unfold Cross; omega))

theorem Trap.filled_left (t : Trap G α p q β T) (a : Window G α p q β)
    (g : Gap T u v) (c : Cross α p q β u v) (all : AllSpanned T α p q β)
    (r : Ray T (v-u) v) (du : (v-u) ∣ u)
    (hx : x ∈ T ∩ Icc α q) (hy : y ∈ T ∩ Icc α q) (xy : x < y)
    (hg : Int.gcd x y = 1) :
    α ≤ v-u ∧ 2*(v-u) ≤ u ∧ Icc (v-u) u ⊆ T := by
  have hmid := a.middle
  have hpos := a.pos
  have cp := c
  unfold Cross at cp
  have gu := g.skips _ (mem_inter.mp hy).1
  have yi := mem_Icc.mp (mem_inter.mp hy).2
  have xu : x < u := by omega
  have hu : u ∈ T ∩ Icc α q := mem_inter.mpr ⟨g.left,mem_Icc.mpr (by omega)⟩
  obtain ⟨d,D⟩ := t.left a
  have dp := D.pos
  have hw := D.prev hx hu xu
  have wt := (mem_inter.mp hw).1
  have wi := mem_Icc.mp (mem_inter.mp hw).2
  have hp := gcd_adjacent D hx hy hg hw (show u-(u-(d:ℤ)) = d by omega)
  have hprim := gcd_of_factor hp du
  have hs := all _ wt _ g.right (by unfold Cross; omega)
  have hsw := g.step_le hs (by omega) (by omega)
  have hh := g.wide
  have hlt : v-u < u-d := by
    by_contra! hn
    have he : u-d = v-u := by omega
    rw [he] at hprim
    simp at hprim
    omega
  have hr := r.mem _ (by omega) r.hi (dvd_refl _)
  have hn : ¬ Spans T 0 (v-u) (u-d) := by
    intro s
    exact t.no_one a g c all (span_full s hprim (mem_Icc.mpr (by omega)))
  have ha := (t.info a hr wt (by omega) hlt hprim hn).1
  unfold Active at ha
  have ah : α ≤ v-u := by omega
  have h2 : 2*(v-u) ≤ u := by
    have := Int.le_of_dvd (show 0 < u-(v-u) by omega) (dvd_sub du (dvd_refl _))
    omega
  have hm : v-u ∈ T ∩ Icc α q := mem_inter.mpr ⟨hr,mem_Icc.mpr (by omega)⟩
  have hn' : (v-u)+(v-u) ∈ T ∩ Icc α q := mem_inter.mpr
    ⟨r.mem _ (by omega) (by omega) (dvd_add (dvd_refl _) (dvd_refl _)),
      mem_Icc.mpr (by omega)⟩
  have hd : (d:ℤ) ∣ v-u := by simpa using D.divides hm hn'
  have hw' : (d:ℤ) ∣ u-d := dvd_sub (dvd_trans hd du) (dvd_refl _)
  have hd1 : d = 1 := Nat.dvd_one.mp (hp ▸ Int.dvd_gcd hw' (dvd_trans hd du))
  refine ⟨ah,h2,?_⟩
  intro i hi
  obtain ⟨h1,h2'⟩ := mem_Icc.mp hi
  exact (mem_inter.mp (D.fills hm hu h1 h2' (by simp [hd1]))).1

theorem Trap.exception (t : Trap G α p q β T) (a : Window G α p q β)
    (g : Gap T u v) (c : Cross α p q β u v) (all : AllSpanned T α p q β) :
    Cross α p q β 2 6 ∧ 2 ∈ T ∧ 3 ∈ T ∧ 6 ∈ T ∧
      ¬ Spans T 0 2 3 ∧ ¬ AP (T ∩ Icc 2 6) := by
  obtain ⟨r,du⟩ := g.ray (all u g.left v g.right c)
  obtain ⟨x,hx,y,hy,xp,xy,hg,hn⟩ := t.witness
  obtain ⟨ax,ay,-⟩ := t.info a hx hy xp xy hg hn
  have hm := a.middle
  have cp := c
  unfold Cross at cp
  unfold Active at ax ay
  have xu : x < p := by
    by_contra! h
    exact t.no_right_primitive a g c all r du
      (mem_inter.mpr ⟨hx,mem_Icc.mpr (by omega)⟩)
      (mem_inter.mpr ⟨hy,mem_Icc.mpr (by omega)⟩) xy hg
  have yu : y < p := by
    by_contra! h
    exact hn (all x hx y hy (by unfold Cross; omega))
  obtain ⟨ah,hu,sub⟩ := t.filled_left a g c all r du
    (mem_inter.mpr ⟨hx,mem_Icc.mpr (by omega)⟩)
    (mem_inter.mpr ⟨hy,mem_Icc.mpr (by omega)⟩) xy hg
  have hv : v-u = 2 ∧ v = 6 := by
    by_contra h
    obtain ⟨i,lo,hi,hp⟩ := coprime_in_middle g.wide (by omega) h
    have it := sub (mem_Icc.mpr (show v-u ≤ i ∧ i ≤ u by omega))
    exact g.no_primitive_span le_rfl (all i it v g.right (by unfold Cross; omega)) hp
  have h2 := sub (mem_Icc.mpr (show v-u ≤ 2 ∧ 2 ≤ u by omega))
  have h3 := sub (mem_Icc.mpr (show v-u ≤ 3 ∧ 3 ≤ u by omega))
  have h6 : (6:ℤ) ∈ T := hv.2 ▸ g.right
  refine ⟨by unfold Cross; omega,h2,h3,h6,?_,?_⟩
  · intro s
    exact t.no_one a g c all (span_full s (by decide) (mem_Icc.mpr (by decide)))
  · rintro ⟨e,L⟩
    have hi : (2:ℤ) ∈ T ∩ Icc 2 6 := mem_inter.mpr ⟨h2,mem_Icc.mpr (by decide)⟩
    have hj : (3:ℤ) ∈ T ∩ Icc 2 6 := mem_inter.mpr ⟨h3,mem_Icc.mpr (by decide)⟩
    have hk : (6:ℤ) ∈ T ∩ Icc 2 6 := mem_inter.mpr ⟨h6,mem_Icc.mpr (by decide)⟩
    have := L.sep hi hj (by decide)
    have := L.pos
    have skip := g.skips _ (mem_inter.mp (L.prev hj hk (by decide))).1
    omega

end ReserveGrid

end
end Conjectures.Erdos272
