module

public import LeanNext.UnequalGap
public import LeanNext.OpeningRectangle

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and Section
sec:pairs-pivot. Strengthen the first graph case by reserving three
sets of nonedges simultaneously. Two avoiding intervals give a pair
of forbidden regions. An interior avoiding interval also rules out
its opening, and every opening lies outside the two regions. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.UnequalOpenings
open Finset WorstPoint CoverGraph UnequalHigh UnequalGap
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {B Y S H K : Block} {n h p b L : ℕ} {c u x y : ℤ}

theorem sorted_edges {V : Block} {E : ℤ → ℤ → Prop} (g : Graph V E)
    (T : Pool) (sub : T ⊆ pairs V) (bad : ∀ i ∈ T, ¬ E i.1 i.2) :
    (edges V E).card + T.card ≤ V.card.choose 2 := by
  have h : (edges V E).card ≤ (pairs V \ T).card := by
    apply count_cert (fun S i => S = {i.1,i.2})
    · intro S hs
      obtain ⟨x,y,xy,rfl⟩ := (mem_filter.mp hs).2
      rcases lt_or_gt_of_ne (g.ne xy) with h|h
      · refine ⟨(x,y),mem_sdiff.mpr ⟨mem_pairs.mpr ⟨g.left xy,g.left (g.flip xy),h⟩,
          fun hi => bad _ hi xy⟩,rfl⟩
      refine ⟨(y,x),mem_sdiff.mpr ⟨mem_pairs.mpr ⟨g.left (g.flip xy),g.left xy,h⟩,
        fun hi => bad _ hi (g.flip xy)⟩,?_⟩
      ext z
      simp only [mem_insert,mem_singleton,or_comm]
    exact fun _ _ _ _ _ _ a b => a.trans b.symm
  have card := card_sdiff_add_card_eq_card sub
  rw [card_pairs] at card
  omega

def before (a c : ℤ) := (Icc 1 (a-1)).erase c
def outside (n : ℕ) (c q : ℤ) := Icc 1 (c-1) ∪ Icc (q+1) (n : ℤ)

theorem forbidden_card (n : ℕ) {a q : ℤ} (hc : c ∈ board n)
    (ha : c < a) (hq : a ≤ q) :
    (pairs (before a c) ∪ pairs (outside n c q)).card + (c-1).toNat.choose 2 =
      (a-2).toNat.choose 2 + ((c-1).toNat + ((n:ℤ)-q).toNat).choose 2 := by
  have hb := mem_board.mp hc
  have inter : pairs (before a c) ∩ pairs (outside n c q) = pairs (Icc 1 (c-1)) := by
    ext i
    simp only [mem_inter,mem_pairs,before,mem_erase,mem_Icc,outside,mem_union]
    omega
  have cardA : (before a c).card = (a-2).toNat := by
    rw [before,card_erase_of_mem (mem_Icc.mpr (show 1 ≤ c ∧ c ≤ a-1 by omega)),Int.card_Icc]
    omega
  have dis : Disjoint (Icc 1 (c-1)) (Icc (q+1) (n : ℤ)) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have := mem_Icc.mp hx
    have := mem_Icc.mp hy
    omega
  have cardD : (outside n c q).card = (c-1).toNat + ((n:ℤ)-q).toNat := by
    rw [outside,card_union_of_disjoint dis,Int.card_Icc,Int.card_Icc]
    omega
  have cardL : (Icc 1 (c-1)).card = (c-1).toNat := by rw [Int.card_Icc]; omega
  have e := card_union_add_card_inter (pairs (before a c)) (pairs (outside n c q))
  rw [inter,card_pairs,card_pairs,card_pairs,cardL,cardA,cardD] at e
  exact e

/-- The two rows need not be ordinary or extremal. A row on the
right starting at a removes every pair before a. A row there ending
at q removes every pair outside [c+1,q]. -/
theorem simultaneous (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 3 < B.card)
    (hh : H ∈ F) (kh : K ∈ F) (rh : c < lo H) (rk : c < lo K) :
    (triples F).card + (smallProgressions F 4).card +
      (lo H-2).toNat.choose 2 + ((c-1).toNat + ((n:ℤ)-hi K).toNat).choose 2 +
      (GatePay.openings F n c).card ≤
      (n-1).choose 2 + (c-1).toNat.choose 2 := by
  let A := before (lo H) c
  let D := outside n c (hi K)
  let T := pairs A ∪ pairs D
  let M := GatePay.openings F n c
  have hc := mem_board.mp w.point
  have hn := w.good.ne w.many hh
  have kn := w.good.ne w.many kh
  obtain ⟨x,hx,kx⟩ := w.good.hits hh kh hn
  have cross := (lo_le hx).trans (le_hi kx)
  have top := (mem_board.mp (w.inside kh (hi_mem kn))).2
  have sa : A ⊆ (board n).erase c := by
    intro z hz
    simp only [A,before,mem_erase,mem_Icc] at hz
    exact mem_erase.mpr ⟨hz.1,mem_board.mpr (by omega)⟩
  have sd : D ⊆ (board n).erase c := by
    intro z hz
    simp only [D,outside,mem_union,mem_Icc] at hz
    exact mem_erase.mpr ⟨by omega,mem_board.mpr (by omega)⟩
  have sub : T ∪ M ⊆ pairs ((board n).erase c) :=
    union_subset (union_subset (pairs_mono sa) (pairs_mono sd)) (GatePay.openings_sub F n c)
  have dis : Disjoint T M := by
    refine disjoint_left.mpr ?_
    intro i hi hm
    have start := GatePay.open_start hm
    rcases mem_union.mp hi with ha|hd
    · have h' := (mem_pairs.mp ha).2.1
      simp only [A,before,mem_erase,mem_Icc] at h'
      obtain ⟨y,hy,hy'⟩ := w.good.hits hh (GatePay.open_mem hm) hn
      have := lo_le hy
      have := mem_Ioo.mp hy'
      omega
    have h' := (mem_pairs.mp hd).1
    simp only [D,outside,mem_union,mem_Icc] at h'
    obtain ⟨y,hy,hy'⟩ := w.good.hits kh (GatePay.open_mem hm) kn
    have := le_hi hy
    have := mem_Ioo.mp hy'
    omega
  have bad : ∀ i ∈ T ∪ M, ¬ adj F n c i.1 i.2 := by
    intro i hi he
    rcases mem_union.mp hi with ht|hm
    · rcases mem_union.mp ht with ha|hd
      · have h' := mem_pairs.mp ha
        simp only [A,before,mem_erase,mem_Icc] at h'
        have hH : H ∈ avoids F c :=
          mem_avoids.mpr ⟨hh,fun h => rh.not_ge (lo_le h)⟩
        rcases avoider_cover w hH he with h|h <;> have := lo_le h <;> omega
      have h' := mem_pairs.mp hd
      simp only [D,outside,mem_union,mem_Icc] at h'
      have hK : K ∈ avoids F c :=
        mem_avoids.mpr ⟨kh,fun h => rk.not_ge (lo_le h)⟩
      rcases avoider_cover w hK he with h|h <;> have := lo_le h <;>
        have := le_hi h <;> omega
    have start := GatePay.open_start hm
    have hI : Ioo i.1 i.2 ∈ avoids F c :=
      mem_avoids.mpr ⟨GatePay.open_mem hm,fun h => lt_asymm start (mem_Ioo.mp h).1⟩
    rcases avoider_cover w hI he with h|h <;> have := mem_Ioo.mp h <;> omega
  have g := graph w r hk high
  have hcount := sorted_edges g _ sub bad
  rw [card_union_of_disjoint dis,card_erase_of_mem w.point,card_board] at hcount
  have ht := UnequalEnd.all_triples w high g
  have he := forbidden_card n w.point rh cross
  change T.card + _ = _ at he
  unfold M at hcount
  omega

/-- Coordinates of the latest start and earliest end measured from
the centre and the right edge respectively. -/
structure Frame (F : Family) (n : ℕ) (c : ℤ) (H K : Block) (p b : ℕ) : Prop where
  last : H ∈ avoids (ordinary F) c
  first : K ∈ avoids (ordinary F) c
  start : lo H = c+p
  finish : hi K+b = (n:ℤ)+1
  bounds : ∀ S ∈ avoids (ordinary F) c, c < lo S ∧ lo S ≤ c+p ∧ (n:ℤ)+1-b ≤ hi S

theorem ordinary_sub (F : Family) (c : ℤ) : avoids (ordinary F) c ⊆ F :=
  (avoids_sub _ _).trans (step_sub Subset.rfl 1)

theorem ordinary_line (hs : S ∈ avoids (ordinary F) c) : Line S 1 :=
  byStep_line (F := F) Subset.rfl (avoids_sub _ _ hs)

theorem choose (w : Witness F n c B) (ne : (avoids (ordinary F) c).Nonempty)
    (right : ∀ S ∈ avoids (ordinary F) c, c < lo S) :
    ∃ H K p b, Frame F n c H K p b := by
  obtain ⟨H,hH,last⟩ := exists_max_image _ lo ne
  obtain ⟨K,hK,first⟩ := exists_min_image _ hi ne
  have top := (mem_board.mp (w.inside (ordinary_sub _ _ hK)
    (hi_mem (ordinary_line hK).ne))).2
  have hr := right H hH
  refine ⟨H,K,(lo H-c).toNat,((n:ℤ)+1-hi K).toNat,hH,hK,by omega,by omega,?_⟩
  intro S hs
  have := last S hs
  have := first S hs
  exact ⟨right S hs,by omega,by omega⟩

theorem Frame.room (f : Frame F n c H K p b) (w : Witness F n c B) :
    0 < p ∧ 0 < b ∧ c+p+B.card ≤ (n:ℤ)+1 ∧ c+b+B.card ≤ (n:ℤ)+1 ∧
      c+p+b ≤ (n:ℤ)+1 := by
  have size (S : Block) (hs : S ∈ avoids (ordinary F) c) :
      lo S + B.card ≤ hi S + 1 ∧ hi S ≤ n := by
    have h := ordinary_line hs
    have hf := ordinary_sub _ _ hs
    have hm := w.lower S (mem_avoids.mpr ⟨hf,(mem_avoids.mp hs).2⟩)
    have hw := h.width
    rw [Nat.cast_one,mul_one] at hw
    exact ⟨by omega,(mem_board.mp (w.inside hf (hi_mem h.ne))).2⟩
  have ha := f.start
  have hb := f.finish
  have h₁ := f.bounds _ f.last
  have h₂ := f.bounds _ f.first
  have h₃ := size _ f.last
  have h₄ := size _ f.first
  obtain ⟨x,hx,hx'⟩ := w.good.hits (ordinary_sub _ _ f.last)
    (ordinary_sub _ _ f.first) (ordinary_line f.last).ne
  have meet := (lo_le hx).trans (le_hi hx')
  omega

/-- Only the two boundary lists can fail to give an opening. The
common corner is counted once. -/
theorem Frame.openings (f : Frame F n c H K p b) (w : Witness F n c B) :
    (avoids (ordinary F) c).card + 1 ≤ (GatePay.openings F n c).card + p + b := by
  let G := avoids (ordinary F) c
  let A := G.filter fun S => lo S = c+1
  let D := G.filter fun S => c+1 < lo S ∧ hi S = n
  let I := G.filter fun S => c+1 < lo S ∧ hi S < n
  have hc := mem_board.mp w.point
  have pos := (f.room w).1
  have top (S : Block) (hs : S ∈ G) : hi S ≤ n :=
    (mem_board.mp (w.inside (ordinary_sub _ _ hs) (hi_mem (ordinary_line hs).ne))).2
  have ha : A.card ≤ (Icc ((n:ℤ)+1-b) (n:ℤ)).card := by
    apply count_inj hi
    · intro S hs
      have h := (mem_filter.mp hs).1
      exact mem_Icc.mpr ⟨(f.bounds _ h).2.2,top S h⟩
    intro S hs T ht eq
    obtain ⟨hs,h⟩ := mem_filter.mp hs
    obtain ⟨ht,h'⟩ := mem_filter.mp ht
    exact (ordinary_line hs).ext (ordinary_line ht) (h.trans h'.symm) eq
  have hd : D.card ≤ (Icc (c+2) (c+p)).card := by
    apply count_inj lo
    · intro S hs
      obtain ⟨hs,h,_⟩ := mem_filter.mp hs
      exact mem_Icc.mpr ⟨by omega,(f.bounds _ hs).2.1⟩
    intro S hs T ht eq
    obtain ⟨hs,_,h⟩ := mem_filter.mp hs
    obtain ⟨ht,_,h'⟩ := mem_filter.mp ht
    exact (ordinary_line hs).ext (ordinary_line ht) eq (h.trans h'.symm)
  have hi' : I.card ≤ (GatePay.openings F n c).card := by
    apply count_cert (fun S i => S = Ioo i.1 i.2)
    · intro S hs
      obtain ⟨hs,hlo,hhi⟩ := mem_filter.mp hs
      have hl := ordinary_line hs
      have ord := lo_le (hi_mem hl.ne)
      have he : S = Ioo (lo S-1) (hi S+1) := by
        ext z
        rw [Finset.ext_iff.mp hl.interval z,mem_Icc,mem_Ioo]
        omega
      refine ⟨(lo S-1,hi S+1),mem_filter.mpr ⟨mem_links.mpr ?_,?_,?_⟩,he⟩
      · simp only [mem_board]
        omega
      · exact (show c < lo S-1 by omega)
      · exact he ▸ ordinary_sub _ _ hs
    exact fun _ _ _ _ _ _ h h' => h.trans h'.symm
  have sub : G.card ≤ I.card + (A ∪ D).card := by
    apply count_union
    intro S hs
    have up := top S hs
    have low := (f.bounds S hs).1
    by_cases a : lo S = c+1
    · exact .inr (mem_union_left _ (mem_filter.mpr ⟨hs,a⟩))
    by_cases d : hi S = n
    · exact .inr (mem_union_right _ (mem_filter.mpr ⟨hs,by omega,d⟩))
    exact .inl (mem_filter.mpr ⟨hs,by omega,by omega⟩)
  rw [Int.card_Icc] at ha hd
  have both := card_union_le A D
  change G.card + 1 ≤ _
  omega

theorem Frame.deficit (f : Frame F n c H K p b) (w : Witness F n c B)
    (r : Second F c u Y) (hk : Y.card = 3) (high : 3 < B.card) :
    (triples F).card + (smallProgressions F 4).card +
      ((c-1).toNat+p-1).choose 2 + ((c-1).toNat+b-1).choose 2 +
      (avoids (ordinary F) c).card + 1 ≤
      (n-1).choose 2 + (c-1).toNat.choose 2 + p + b := by
  have h := simultaneous w r hk high (ordinary_sub _ _ f.last) (ordinary_sub _ _ f.first)
    (f.bounds _ f.last).1 (f.bounds _ f.first).1
  have h₁ := f.start
  have h₂ := f.finish
  have hc := mem_board.mp w.point
  have room := f.room w
  rw [show (lo H-2).toNat = (c-1).toNat+p-1 by omega,
      show (c-1).toNat+((n:ℤ)-hi K).toNat = (c-1).toNat+b-1 by omega] at h
  have ho := f.openings w
  omega

theorem Frame.area (f : Frame F n c H K p b) (w : Witness F n c B)
    (hn : 220 ≤ n) (hu : n ≤ 299) :
    3*(longRoot F c).card ≤ 5*((c-1).toNat*(n-c.toNat-p))+18*n := by
  have ha := f.start
  have hc := mem_board.mp w.point
  refine root_area w hn hu (x := c) (y := lo H) ?_ (by omega) (by omega) (by omega)
  intro T ht
  have hs := mem_through.mp (regular_sub _ (mem_filter.mp ht).1)
  obtain ⟨x,hx,hx'⟩ := w.good.hits (ordinary_sub _ _ f.last) hs.1 (ordinary_line f.last).ne
  exact ⟨lo_le hs.2,(lo_le hx).trans (le_hi hx')⟩

/-- Keep the two endpoint positions until after paying the crooked
rows. In particular each of the ordinary avoiders except the boundary
lists is charged only half the usual price. -/
theorem Frame.charge (f : Frame F n c H K p b) (w : Witness F n c B)
    (r : Second F c u Y) (hk : Y.card = 3) (hn : 220 ≤ n) (hu : n ≤ 299)
    (tall : 2*n ≤ 5*B.card) :
    let l := (c-1).toNat
    120*F.card + 60*((l+p-1).choose 2 + (l+b-1).choose 2) ≤
      120*((avoidRows F c).card + evenAllowance n (floorHeight n)) + 60 +
      375*n + 95*(l*(n-c.toNat-p)) +
      60*(2*(n-1).choose 2 + exceptional n + l.choose 2 + p + b +
        (avoids (ordinary F) c).card) := by
  have split : (regular (through F c)).card ≤ (smallProgressions F 4).card +
      (longRoot F c).card := by
    apply count_union
    intro S hS
    rcases lt_or_ge S.card 4 with h|h
    · obtain ⟨hf,hap,h3⟩ := mem_regular.mp hS
      exact .inl (mem_filter.mpr ⟨mem_regular.mpr ⟨through_sub F c hf,hap,h3⟩,h⟩)
    exact .inr (mem_filter.mpr ⟨hS,h⟩)
  have hp := pure_root (w.inside.sub (through_sub F c)) (star_through F c)
  have hr := ProtectedPairs.full_count w.good w.inside w.point
  have he : (ProtectedPairs.singles F c).card ≤ exceptional n :=
    SinglePair.singles_strong w.good w.inside w.point
  have hs := root_split F c
  have hd := partition w r hk
  have hv := avoider_bound w hn tall
  have ht := f.deficit w r hk (by omega)
  have ha := f.area w hn hu
  dsimp only
  omega

def discount (n : ℕ) := (9*n+24)/25-1

def checkDiscount (n : ℕ) :=
  decide (22*n + 4*evenAllowance n (floorHeight n) ≤ discount n * discount n + 34)

def checkRange : ℕ → Bool
  | 0 => true
  | j+1 => checkDiscount (220+j) && checkRange j

theorem check_sound {j : ℕ} (hs : checkRange j = true) (hl : 220 ≤ n) (hu : n < 220+j) :
    checkDiscount n = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [checkRange,Bool.and_eq_true] at hs
    rcases eq_or_lt_of_le (show n ≤ 220+j by omega) with e|e
    · subst n
      exact hs.1
    exact ih hs.2 e

set_option maxRecDepth 5000 in
theorem ranges : checkRange 80 = true := by decide +kernel

theorem choose_eq (k : ℕ) : 2*k.choose 2 + k = k*k := by
  have h := pairs_card (board k)
  rw [card_pairs,card_board] at h
  exact h

theorem choose_shift (x : ℕ) (hx : 0 < x) :
    2*(x-1).choose 2 + 3*x = x*x + 2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  rw [Nat.succ_sub_one]
  nlinarith only [choose_eq t]

/-- The square of the short corner of the ordinary rectangle pays
for the surviving through progressions. -/
theorem arithmetic {l z o t a : ℕ} (hp : 0 < p) (hb : 0 < b)
    (short : 2*o + t^2 ≤ 2*p*b)
    (ht : a+l ≤ t) (edge : 95*z + 150 ≤ 60*(p+b) + 60*a) :
    60*(l.choose 2 + o) + 95*(l*z) + 30*(a*a) + 120 ≤
      60*((l+p-1).choose 2 + (l+b-1).choose 2) + 90*(p+b) := by
  have square := Nat.pow_le_pow_left ht 2
  have side := Nat.mul_le_mul_left l edge
  have h1 := choose_shift (l+p) (by omega)
  have h2 := choose_shift (l+b) (by omega)
  nlinarith only [short,square,side,h1,h2,choose_eq l,basic_square p b,Nat.zero_le (l*l)]

/-- The small-graph case when the endpoints of the ordinary list
are sufficiently far apart. -/
theorem Frame.broad (f : Frame F n c H K p b) (w : Witness F n c B)
    (r : Second F c u Y) (hk : Y.card = 3) (hn : 220 ≤ n) (hu : n ≤ 299)
    (tall : 2*n ≤ 5*B.card) (spread : 34*n ≤ 25*(p+b+B.card)) : F.card ≤ szabo n := by
  by_cases large : lowBound n < (avoidRows F c).card
  · exact large_graph w r hk hn hu tall large
  by_contra! big
  have cap := HeightConclusion.height w big
  have hc := mem_board.mp w.point
  obtain ⟨hp,hb,ha,hd,he⟩ := f.room w
  have short := OpeningRectangle.bound w f.bounds ha hd
  have ar := arithmetic (l := (c-1).toNat) (a := discount n) (z := n-c.toNat-p)
    hp hb short (by unfold discount; omega) (by unfold discount; omega)
  have hcharge := f.charge w r hk hn hu tall
  dsimp only at hcharge
  have h := check_sound ranges hn (by omega)
  unfold checkDiscount at h
  have ht := of_decide_eq_true h
  have hbase := base_decomp w.point
  rw [links_card w.point,card_board] at hbase
  unfold szabo at big
  unfold lowBound at large
  unfold exceptional at hcharge
  omega

end
end Conjectures.Erdos272.Middle.UnequalOpenings
