module

public import Lean272.TwoPairs
public import Conjectures.Erdos272.PairRayFixed

/-! The four witness configurations in paper/tex/pairs.tex, Proposition
prop:pairs-equal, and the empty-intersection alternative of the exceptional
orbit in paper/tex/twentyone.tex. See also paper/guide/tex/partition.tex, Equal minima. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleCore
open Finset WorstPoint
open scoped Classical

variable {F G : Family} {A B C Y : Block} {n : ℕ} {a b c u x y z : ℤ}

def NoCommon (G : Family) : Prop := ∀ t : ℤ, ∃ S ∈ G, t ∉ S

def Critical (G : Family) : Prop :=
  ∀ S ∈ G, ∃ t : ℤ, t ∉ S ∧ ∀ T ∈ G, T ≠ S → t ∈ T

def Outside (x a b c : ℤ) : Prop := x ≠ a ∧ x ≠ b ∧ x ≠ c

/-- The last two witnesses are triples in every case. The first witness
is either the pair bc or the triple bcx. -/
structure Frame (G : Family) (a b c x y z : ℤ) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  ox : Outside x a b c
  oy : Outside y a b c
  oz : Outside z a b c
  second : ({a,c,y} : Block) ∈ G
  third : ({a,b,z} : Block) ∈ G

/-- Cases II, III and IV, normalized so that in each three-row case
x and z form a specified *distinct* pair. -/
def TripleCase (G : Family) (a b c x y z : ℤ) : Prop :=
  ({b,c,x} : Block) ∈ G ∧
  ((G.card = 4 ∧ x = y ∧ y = z ∧ ({a,b,c} : Block) ∈ G) ∨
   (G.card = 3 ∧ x = y ∧ x ≠ z) ∨
   (G.card = 3 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z))

theorem Frame.enlarge (f : Frame G a b c x y z) (h : G ⊆ F) :
    Frame F a b c x y z :=
  ⟨f.ab, f.ac, f.bc, f.ox, f.oy, f.oz, h f.second, h f.third⟩

theorem minimal (h : NoCommon F) :
    ∃ G ⊆ F, NoCommon G ∧ Critical G := by
  have hne : (F.powerset.filter NoCommon).Nonempty :=
    ⟨F, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, h⟩⟩
  obtain ⟨G, hg, least⟩ := exists_min_image _ card hne
  obtain ⟨hsub, hmiss⟩ := mem_filter.mp hg
  have gs := mem_powerset.mp hsub
  refine ⟨G, gs, hmiss, ?_⟩
  intro S hs
  have hdrop : ¬ NoCommon (G.erase S) := by
    intro hh
    have he : G.erase S ⊆ F := fun _ ht => gs (mem_erase.mp ht).2
    have hle := least (G.erase S) (mem_filter.mpr ⟨mem_powerset.mpr he, hh⟩)
    rw [card_erase_of_mem hs] at hle
    have hp := card_pos.mpr (show G.Nonempty from ⟨S, hs⟩)
    omega
  obtain ⟨t, ht⟩ : ∃ t : ℤ, ∀ T ∈ G.erase S, t ∈ T := by
    by_contra! hh
    exact hdrop hh
  refine ⟨t, ?_, fun T hT hn => ht T (mem_erase.mpr ⟨hn, hT⟩)⟩
  obtain ⟨T, hT, hn⟩ := hmiss t
  by_cases he : T = S
  · exact he ▸ hn
  exact (hn (ht T (mem_erase.mpr ⟨he, hT⟩))).elim

theorem extra (hA : A.card = 3) (ha : a ∉ A) (hb : b ∈ A) (hc : c ∈ A)
    (hbc : b ≠ c) : ∃ x, Outside x a b c ∧ A = {b,c,x} := by
  have hce : c ∈ A.erase b := mem_erase.mpr ⟨hbc.symm, hc⟩
  have hone : ((A.erase b).erase c).card = 1 := by
    rw [card_erase_of_mem hce, card_erase_of_mem hb, hA]
  obtain ⟨x, hx⟩ := card_eq_one.mp hone
  have hm : x ∈ (A.erase b).erase c := by rw [hx, mem_singleton]
  obtain ⟨hxc, hxe⟩ := mem_erase.mp hm
  obtain ⟨hxb, hxA⟩ := mem_erase.mp hxe
  refine ⟨x, ⟨fun e => ha (e ▸ hxA), hxb, hxc⟩, ?_⟩
  rw [← insert_erase hb, ← insert_erase hce, hx]

private theorem swap (s t v : ℤ) : ({s,t,v} : Block) = {t,s,v} := by
  ext q
  simp only [mem_insert, mem_singleton]
  exact or_left_comm

/-- Classify an inclusion-minimal obstruction using only intersection,
without any arithmetic progression or ambient-board assumption. -/
theorem classify_minimal (hsize : ∀ S ∈ G, S.card = 3)
    (hmeet : ∀ S ∈ G, ∀ T ∈ G, S ≠ T → ∃ t ∈ S, t ∈ T)
    (hm : NoCommon G) (hc : Critical G) :
    3 ≤ G.card ∧ G.card ≤ 4 ∧
      ∃ a b c x y z, Frame G a b c x y z ∧ TripleCase G a b c x y z := by
  obtain ⟨A, hA, _⟩ := hm 0
  obtain ⟨s, hs⟩ := card_pos.mp (show 0 < A.card by rw [hsize A hA]; decide)
  obtain ⟨B, hB, hsb⟩ := hm s
  have hAB : A ≠ B := fun e => hsb (e ▸ hs)
  obtain ⟨t, htA, htB⟩ := hmeet A hA B hB hAB
  obtain ⟨C, hC, htC⟩ := hm t
  have hAC : A ≠ C := fun e => htC (e ▸ htA)
  have hBC : B ≠ C := fun e => htC (e ▸ htB)
  obtain ⟨a, ha, fa⟩ := hc A hA
  obtain ⟨b, hb, fb⟩ := hc B hB
  obtain ⟨c, hn, fc⟩ := hc C hC
  have hab : a ≠ b := fun e => hb (e ▸ fa B hB hAB.symm)
  have hac : a ≠ c := fun e => hn (e ▸ fa C hC hAC.symm)
  have hbc : b ≠ c := fun e => hn (e ▸ fb C hC hBC.symm)
  obtain ⟨x, hx, eA⟩ := extra (hsize A hA) ha (fb A hA hAB) (fc A hA hAC) hbc
  obtain ⟨y, hy, eB⟩ := extra (hsize B hB) hb (fa B hB hAB.symm) (fc B hB hBC) hac
  obtain ⟨z, hz, eC⟩ := extra (hsize C hC) hn (fa C hC hAC.symm) (fb C hC hBC.symm) hab
  have oy : Outside y a b c := ⟨hy.2.1, hy.1, hy.2.2⟩
  have oz : Outside z a b c := ⟨hz.2.1, hz.2.2, hz.1⟩
  have ma : ({b,c,x} : Block) ∈ G := eA ▸ hA
  have mb : ({a,c,y} : Block) ∈ G := eB ▸ hB
  have mc : ({a,b,z} : Block) ∈ G := eC ▸ hC
  have frame : Frame G a b c x y z := ⟨hab, hac, hbc, hx, oy, oz, mb, mc⟩
  let P : Family := {A,B,C}
  have hp : P.card = 3 := by simp [P, hAB, hAC, hBC]
  have ps : P ⊆ G := insert_subset hA (insert_subset hB (singleton_subset_iff.mpr hC))
  have rest (D : Block) (hd : D ∈ G) (h : D ∉ P) :
      D = {a,b,c} ∧ x = y ∧ y = z := by
    simp only [P, mem_insert, mem_singleton, not_or] at h
    obtain ⟨da, db, dc⟩ := h
    have sub : ({a,b,c} : Block) ⊆ D :=
      insert_subset (fa D hd da) (insert_subset (fb D hd db)
        (singleton_subset_iff.mpr (fc D hd dc)))
    have eq : D = {a,b,c} :=
      (eq_of_subset_of_card_le sub (by rw [hsize D hd]; simp [hab, hac, hbc])).symm
    obtain ⟨w, hw, fw⟩ := hc D hd
    rw [eq] at hw
    simp only [mem_insert, mem_singleton, not_or] at hw
    have wa := fw A hA (Ne.symm da)
    have wb := fw B hB (Ne.symm db)
    have wc := fw C hC (Ne.symm dc)
    rw [eA, mem_insert, mem_insert, mem_singleton] at wa
    rw [eB, mem_insert, mem_insert, mem_singleton] at wb
    rw [eC, mem_insert, mem_insert, mem_singleton] at wc
    have wx := (wa.resolve_left hw.2.1).resolve_left hw.2.2
    have wy := (wb.resolve_left hw.1).resolve_left hw.2.2
    have wz := (wc.resolve_left hw.1).resolve_left hw.2.1
    exact ⟨eq, wx.symm.trans wy, wy.symm.trans wz⟩
  have sub : G ⊆ insert ({a,b,c} : Block) P := by
    intro D hd
    by_cases h : D ∈ P
    · exact mem_insert.mpr (Or.inr h)
    exact mem_insert.mpr (Or.inl (rest D hd h).1)
  have hlow := card_le_card ps
  rw [hp] at hlow
  have hu := (card_le_card sub).trans (card_insert_le _ _)
  rw [hp] at hu
  refine ⟨hlow, hu, ?_⟩
  by_cases same : x = y ∧ y = z
  · obtain ⟨D, hd, hd'⟩ := hm x
    have out : D ∉ P := by
      intro h
      apply hd'
      simp only [P, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · rw [eA]; simp
      · rw [eB, same.1]; simp
      rw [eC, same.1, same.2]; simp
    have inc : insert D P ⊆ G := insert_subset hd ps
    have hle := card_le_card inc
    rw [card_insert_of_notMem out, hp] at hle
    exact ⟨a,b,c,x,y,z,frame,ma,Or.inl ⟨by omega, same.1, same.2, (rest D hd out).1 ▸ hd⟩⟩
  have eq : G = P := Subset.antisymm (fun D hd => by
    by_contra h
    exact same (rest D hd h).2) ps
  have hg : G.card = 3 := by rw [eq, hp]
  by_cases hxy : x = y
  · have hxz : x ≠ z := fun e => same ⟨hxy, hxy.symm.trans e⟩
    exact ⟨a,b,c,x,y,z,frame,ma,Or.inr (Or.inl ⟨hg,hxy,hxz⟩)⟩
  by_cases hxz : x = z
  · have f : Frame G a c b x z y :=
      ⟨hac, hab, hbc.symm, ⟨hx.1,hx.2.2,hx.2.1⟩, ⟨oz.1,oz.2.2,oz.2.1⟩,
        ⟨oy.1,oy.2.2,oy.2.1⟩, mc, mb⟩
    exact ⟨a,c,b,x,z,y,f,by rw [swap c b x]; exact ma,Or.inr (Or.inl ⟨hg,hxz,hxy⟩)⟩
  by_cases hyz : y = z
  · have f : Frame G b c a y z x :=
      ⟨hbc, hab.symm, hac.symm, ⟨oy.2.1,oy.2.2,oy.1⟩, ⟨oz.2.1,oz.2.2,oz.1⟩,
        ⟨hx.2.1,hx.2.2,hx.1⟩, by rw [swap b a z]; exact mc, ma⟩
    exact ⟨b,c,a,y,z,x,f,by rw [swap c a y]; exact mb,Or.inr (Or.inl ⟨hg,hyz,Ne.symm hxy⟩)⟩
  exact ⟨a,b,c,x,y,z,frame,ma,Or.inr (Or.inr ⟨hg,hxy,hxz,hyz⟩)⟩

/-- The minimal certificate on triples, including the exceptional orbit
at 21. The ambient family may have larger members. -/
theorem witness (hf : Good F) (empty : ∀ t : ℤ, ∃ S ∈ F, S.card = 3 ∧ t ∉ S) :
    ∃ G ⊆ F, (∀ S ∈ G, S.card = 3) ∧ NoCommon G ∧ Critical G ∧
      3 ≤ G.card ∧ G.card ≤ 4 ∧
      ∃ a b c x y z, Frame G a b c x y z ∧ TripleCase G a b c x y z := by
  let T := F.filter fun S => S.card = 3
  have ht : NoCommon T := by
    intro t
    obtain ⟨S, hs, hk, hm⟩ := empty t
    exact ⟨S, mem_filter.mpr ⟨hs,hk⟩, hm⟩
  obtain ⟨G, gs, hm, hc⟩ := minimal ht
  have hsize : ∀ S ∈ G, S.card = 3 := fun _ hs => (mem_filter.mp (gs hs)).2
  have sub : G ⊆ F := fun _ hs => (mem_filter.mp (gs hs)).1
  exact ⟨G, sub, hsize, hm, hc, classify_minimal hsize
    (fun _ hs _ hu hn => hf.meets (sub hs) (sub hu) hn) hm hc⟩

/-- The actual equal shortest-avoider hypotheses. In case I the pair
must be the two distinguished points. In the other cases there is no pair. -/
theorem equal_three (w : Witness F n c B) (r : Second F c u Y)
    (hh : B.card = 3) (hk : Y.card = 3) :
    (({c,u} : Block) ∈ F ∧ ∃ a y z, Frame F a c u y y z) ∨
    ((tiny F).card = 0 ∧ ∃ G ⊆ F, ∃ a b c x y z,
      Frame G a b c x y z ∧ TripleCase G a b c x y z) := by
  by_cases pair : ({c,u} : Block) ∈ F
  · obtain ⟨hb, hb'⟩ := mem_avoids.mp w.misses
    obtain ⟨hy, hy'⟩ := mem_avoids.mp r.misses
    have ne : B.Nonempty := card_pos.mp (by omega)
    have ny : Y.Nonempty := card_pos.mp (by omega)
    obtain ⟨a, ha, ha'⟩ := w.good.hits hb hy ne
    obtain ⟨v, hv, hv'⟩ := w.good.hits hb pair ne
    obtain ⟨s, hs, hs'⟩ := w.good.hits hy pair ny
    rw [mem_insert, mem_singleton] at hv' hs'
    have ub : u ∈ B := (hv'.resolve_left (fun e => hb' (e ▸ hv))) ▸ hv
    have cy : c ∈ Y := (hs'.resolve_right (fun e => hy' (e ▸ hs))) ▸ hs
    have ac : a ≠ c := fun e => hb' (e ▸ ha)
    have au : a ≠ u := fun e => hy' (e ▸ ha')
    obtain ⟨y, oy, eB⟩ := extra hh hb' ha ub au
    obtain ⟨z, oz, eY⟩ := extra hk hy' ha' cy ac
    have out : Outside y a c u := ⟨oy.2.1,oy.1,oy.2.2⟩
    exact Or.inl ⟨pair,a,y,z,ac,au,r.diff,out,out,⟨oz.2.1,oz.2.2,oz.1⟩,eB ▸ hb,eY ▸ hy⟩
  have none : ∀ S ∈ F, 2 < S.card := by
    intro S hs
    by_contra! h
    have cs : c ∈ S := by
      by_contra hn
      have := w.lower S (mem_avoids.mpr ⟨hs, hn⟩)
      omega
    have us : u ∈ S := by
      by_contra hn
      have := r.lower S (mem_avoids.mpr ⟨hs, hn⟩)
      omega
    have inc : ({c,u} : Block) ⊆ S := insert_subset cs (singleton_subset_iff.mpr us)
    exact pair ((eq_of_subset_of_card_le inc (by simpa [r.diff] using h)) ▸ hs)
  have empty : ∀ t : ℤ, ∃ S ∈ F, S.card = 3 ∧ t ∉ S := by
    intro t
    obtain ⟨S, hs, hm, hsize⟩ := w.others t
    have := none S hs
    exact ⟨S, hs, by omega, hm⟩
  obtain ⟨G, gs, _, _, _, _, _, rest⟩ := witness w.good empty
  right
  refine ⟨card_eq_zero.mpr ?_, G, gs, rest⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro S hs
  exact (none S (mem_tiny.mp hs).1).not_ge (mem_tiny.mp hs).2

/-! The seven prices in paper/guide/tex/partition.tex. Only the two prescribed
points and the forbidden points are used in each application of the
fixed-pair theorem. -/

def Cost (F : Family) (P : Block → Prop) (t : ℕ) : Prop :=
  ∀ G ⊆ crooked F, (∀ S ∈ G, P S) → G.card ≤ t

theorem Cost.join {P Q : Block → Prop} {i j : ℕ} (hp : Cost F P i) (hq : Cost F Q j) :
    Cost F (fun S => P S ∨ Q S) (i + j) := by
  intro G hs h
  have split : G.card ≤ (G.filter P).card + (G.filter Q).card := by
    apply count_union
    intro S hS
    rcases h S hS with h1 | h2
    · exact Or.inl (mem_filter.mpr ⟨hS, h1⟩)
    exact Or.inr (mem_filter.mpr ⟨hS, h2⟩)
  exact split.trans (Nat.add_le_add
    (hp _ ((filter_subset _ _).trans hs) (fun _ hS => (mem_filter.mp hS).2))
    (hq _ ((filter_subset _ _).trans hs) (fun _ hS => (mem_filter.mp hS).2)))

def Pinned (a b : ℤ) (D S : Block) : Prop :=
  a ∈ S ∧ b ∈ S ∧ ∀ v ∈ D, v ∉ S

theorem pinned_price (hf : Good F) (hb : Inside n F) (hab : a ≠ b)
    {D : Block} (hd : D ⊆ board n) (t : ℕ) (ht : D.card + 2 = t) :
    Cost F (Pinned a b D) (n - t) := by
  intro G gs hg
  by_cases he : G.Nonempty
  · obtain ⟨S, hs⟩ := he
    have sub : G ⊆ F := fun _ h => (mem_crooked.mp (gs h)).1
    have avail (T : Block) (hT : T ∈ G) (v : ℤ) (hv : v ∈ T) : v ∈ board n \ D :=
      mem_sdiff.mpr ⟨hb (sub hT) hv, fun hdv => (hg T hT).2.2 v hdv hv⟩
    have ha := avail S hs a (hg S hs).1
    have hbu : b ∈ (board n \ D).erase a :=
      mem_erase.mpr ⟨hab.symm, avail S hs b (hg S hs).2.1⟩
    have fee : G.card ≤ (((board n \ D).erase a).erase b).card := by
      apply PairRay.fixed_off_board (hf.sub sub) (fun {_} h => (hg _ h).1)
        (fun {_} h => (hg _ h).2.1) hab (fun _ h => (mem_crooked.mp (gs h)).2)
      intro T hT v hv h1 h2
      exact mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, avail T hT v hv⟩⟩
    rw [card_erase_of_mem hbu, card_erase_of_mem ha, card_sdiff_of_subset hd, card_board] at fee
    omega
  rw [not_nonempty_iff_eq_empty.mp he, card_empty]
  exact Nat.zero_le _

theorem hit_three (hf : Good F) (hs : ({a,b,c} : Block) ∈ F) {S : Block} (hS : S ∈ F) :
    a ∈ S ∨ b ∈ S ∨ c ∈ S := by
  obtain ⟨v, hv, hv'⟩ := hf.hits hs hS ⟨a, by simp⟩
  rw [mem_insert, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact Or.inl hv'
  · exact Or.inr (Or.inl hv')
  exact Or.inr (Or.inr hv')

theorem Frame.points (f : Frame F a b c x y z) (hb : Inside n F) :
    a ∈ board n ∧ b ∈ board n ∧ c ∈ board n :=
  ⟨hb f.second (by simp), hb f.third (by simp), hb f.second (by simp)⟩

theorem Frame.groups (f : Frame F a b c x y z) (hf : Good F) (hb : Inside n F)
    (first : ∀ S ∈ F, b ∈ S ∨ c ∈ S ∨ x ∈ S)
    {k : ℕ} (last : Cost F (fun S => a ∉ S ∧ b ∉ S ∧ c ∉ S) k) :
    (crooked F).card ≤ n - 2 + 2 * (n - 3) + 3 * (n - 4) + k := by
  obtain ⟨ha, hb', hc⟩ := f.points hb
  have p1 := pinned_price hf hb f.ab (empty_subset (board n)) 2 (by simp)
  have p2 := pinned_price hf hb f.ac (singleton_subset_iff.mpr hb') 3 (by simp)
  have p3 := pinned_price hf hb f.bc (singleton_subset_iff.mpr ha) 3 (by simp)
  have p4 := pinned_price hf hb f.ox.1.symm (insert_subset hb' (singleton_subset_iff.mpr hc))
    4 (by simp [f.bc])
  have p5 := pinned_price hf hb f.oy.2.1.symm (insert_subset ha (singleton_subset_iff.mpr hc))
    4 (by simp [f.ac])
  have p6 := pinned_price hf hb f.oz.2.2.symm (insert_subset ha (singleton_subset_iff.mpr hb'))
    4 (by simp [f.ab])
  have split := p1.join (p2.join (p3.join (p4.join (p5.join (p6.join last)))))
  refine (split (crooked F) Subset.rfl ?_).trans (by omega)
  intro S hS
  have hs := (mem_crooked.mp hS).1
  by_cases sa : a ∈ S
  · by_cases sb : b ∈ S
    · exact Or.inl ⟨sa,sb,by simp⟩
    right
    by_cases sc : c ∈ S
    · exact Or.inl ⟨sa,sc,by simp [sb]⟩
    have sx := ((first S hs).resolve_left sb).resolve_left sc
    exact Or.inr (Or.inr (Or.inl ⟨sa,sx,by simp [sb,sc]⟩))
  right
  right
  by_cases sb : b ∈ S
  · by_cases sc : c ∈ S
    · exact Or.inl ⟨sb,sc,by simp [sa]⟩
    have sy := ((hit_three hf f.second hs).resolve_left sa).resolve_left sc
    exact Or.inr (Or.inr (Or.inl ⟨sb,sy,by simp [sa,sc]⟩))
  right
  right
  right
  by_cases sc : c ∈ S
  · have sz := ((hit_three hf f.third hs).resolve_left sa).resolve_left sb
    exact Or.inl ⟨sc,sz,by simp [sa,sb]⟩
  exact Or.inr ⟨sa,sb,sc⟩

theorem triple_price (hf : Good F) (hb : Inside n F) (hn : 5 ≤ n)
    (gs : G ⊆ F) (f : Frame G a b c x y z) (ht : TripleCase G a b c x y z) :
    (crooked F).card ≤ 7 * n - 25 := by
  have ff := f.enlarge gs
  have first := fun S (hs : S ∈ F) => hit_three hf (gs ht.1) hs
  have last : Cost F (fun S => a ∉ S ∧ b ∉ S ∧ c ∉ S) (n - 5) := by
    intro H hh hmiss
    by_cases he : x = z
    · have hmain : ({a,b,c} : Block) ∈ F := by
        rcases ht.2 with h | h | h
        · exact gs h.2.2.2
        · exact (h.2.2 he).elim
        exact (h.2.2.1 he).elim
      have h0 : H = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro S hs
        obtain ⟨sa,sb,sc⟩ := hmiss S hs
        exact sc (((hit_three hf hmain (mem_crooked.mp (hh hs)).1).resolve_left sa).resolve_left sb)
      rw [h0, card_empty]
      exact Nat.zero_le _
    obtain ⟨ha,hb',hc⟩ := ff.points hb
    have sub : ({a,b,c} : Block) ⊆ board n :=
      insert_subset ha (insert_subset hb' (singleton_subset_iff.mpr hc))
    apply pinned_price hf hb he sub 5 (by simp [f.ab,f.ac,f.bc]) H hh
    intro S hs
    have hS := (mem_crooked.mp (hh hs)).1
    obtain ⟨sa,sb,sc⟩ := hmiss S hs
    have sx := ((first S hS).resolve_left sb).resolve_left sc
    have sz := ((hit_three hf ff.third hS).resolve_left sa).resolve_left sb
    exact ⟨sx,sz,by simp [sa,sb,sc]⟩
  exact (ff.groups hf hb first last).trans (by omega)

/-- The exceptional orbit may retain its prescribed X as an additional
constraint. The empty-intersection argument needs only the triple witnesses. -/
theorem empty_triples_price (hf : Good F) (hb : Inside n F) (hn : 5 ≤ n)
    (empty : ∀ t : ℤ, ∃ S ∈ F, S.card = 3 ∧ t ∉ S) :
    (crooked F).card ≤ 7 * n - 25 := by
  obtain ⟨G,gs,_,_,_,_,_,a,b,c,x,y,z,f,ht⟩ := witness hf empty
  exact triple_price hf hb hn gs f ht

/-- The common crooked-plus-pair allowance used in Proposition
prop:pairs-equal before applying any regular-grid estimates. -/
theorem equal_three_price (w : Witness F n c B) (r : Second F c u Y)
    (hh : B.card = 3) (hk : Y.card = 3) (hn : 6 ≤ n) :
    (crooked F).card + (tiny F).card ≤ 7 * n - 25 := by
  rcases equal_three w r hh hk with ⟨pair,a,y,z,f⟩ | ⟨no,G,gs,a,b,d,x,y,z,f,h⟩
  · have hit (S : Block) (hs : S ∈ F) : c ∈ S ∨ u ∈ S := by
      obtain ⟨v,hv,hv'⟩ := w.good.hits pair hs ⟨c,by simp⟩
      rw [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Or.inl hv'
      exact Or.inr hv'
    have first (S : Block) (hs : S ∈ F) : c ∈ S ∨ u ∈ S ∨ y ∈ S := by
      rcases hit S hs with h | h
      · exact Or.inl h
      exact Or.inr (Or.inl h)
    have last : Cost F (fun S => a ∉ S ∧ c ∉ S ∧ u ∉ S) 0 := by
      intro H hs hm
      have h0 : H = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro S hS
        obtain ⟨_,sc,su⟩ := hm S hS
        exact su ((hit S (mem_crooked.mp (hs hS)).1).resolve_left sc)
      simp [h0]
    have bound := f.groups w.good w.inside first last
    have lone := (TwoPairs.three_le_second_iff w r).mp hk.ge
    omega
  have bound := triple_price w.good w.inside (by omega) gs f h
  omega

end Conjectures.Erdos272.Middle.TripleCore
