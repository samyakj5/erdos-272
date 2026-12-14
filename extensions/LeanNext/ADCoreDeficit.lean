module

public import LeanNext.UnequalOpenings
public import LeanNext.ReducedPairs

/-! paper/tex/pairs.tex, Proposition prop:pairs-long. The common
interval of the ordinary avoiding rows gives new forbidden edges,
disjoint from both ordinary endpoint deficits and every opening. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADCoreDeficit
open Finset WorstPoint CoverGraph GatePay UnequalHigh UnequalOpenings
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {B Y H K S : Block} {n p b : ℕ} {c u x : ℤ} {E : Pool}

def Extra (F : Family) (n : ℕ) (c : ℤ) (H K : Block) (E : Pool) : Prop :=
  E ⊆ links c (board n) ∧
  (∀ i ∈ E, i.1 ∈ Icc (lo H) (hi K) ∨ i.2 ∈ Icc (lo H) (hi K)) ∧
  (∀ i ∈ E, ¬ adj F n c i.1 i.2)

theorem core_sub (f : UnequalOpenings.Frame F n c H K p b)
    (hs : S ∈ avoids (ordinary F) c) : Icc (lo H) (hi K) ⊆ S := by
  intro x hx
  have h := f.bounds S hs
  have := f.start
  have := f.finish
  rw [(ordinary_line hs).interval,mem_Icc]
  rw [mem_Icc] at hx
  omega

theorem common_opening {i : Pair} (w : Witness F n c B)
    (f : UnequalOpenings.Frame F n c H K p b) (high : 3 ≤ B.card)
    (hop : i ∈ openings F n c) : Icc (lo H) (hi K) ⊆ Ioo i.1 i.2 := by
  have hm := open_mem hop
  have off : Ioo i.1 i.2 ∈ avoids F c :=
    mem_avoids.mpr ⟨hm,fun h => lt_asymm (open_start hop) (mem_Ioo.mp h).1⟩
  have size := w.lower _ off
  obtain ⟨x,hx⟩ := w.good.ne w.many hm
  have mid := mem_Ioo.mp hx
  have line : Line (Ioo i.1 i.2) 1 := by
    rw [show Ioo i.1 i.2 = Icc (i.1+1) (i.2-1) by
      ext y
      rw [mem_Ioo,mem_Icc]
      omega]
    exact ap_Icc (by omega)
  have reg : Ioo i.1 i.2 ∈ regular F := mem_regular.mpr ⟨hm,line.ap,by omega⟩
  exact core_sub f (mem_avoids.mpr
    ⟨mem_byStep.mpr ⟨reg,line.step_eq (by omega)⟩,(mem_avoids.mp off).2⟩)

theorem larger_pool (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (high : 3 < B.card) (extra : Extra F n c H K E)
    (g : Graph ((board n).erase c) (adj F n c)) :
    (edges ((board n).erase c) (adj F n c)).card +
      ((c-1).toNat+p-1).choose 2 + ((c-1).toNat+b-1).choose 2 +
      (openings F n c).card + E.card ≤ (n-1).choose 2 + (c-1).toNat.choose 2 := by
  let A := before (lo H) c
  let D := outside n c (hi K)
  let T := pairs A ∪ pairs D
  let M := openings F n c
  have hc := mem_board.mp w.point
  have room := f.room w
  have hh := ordinary_sub _ _ f.last
  have kh := ordinary_sub _ _ f.first
  have hn := (ordinary_line f.last).ne
  have kn := (ordinary_line f.first).ne
  have rh := (f.bounds _ f.last).1
  have rk := (f.bounds _ f.first).1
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
  have sub : T ∪ M ∪ E ⊆ pairs ((board n).erase c) :=
    union_subset (union_subset (union_subset (pairs_mono sa) (pairs_mono sd))
      (openings_sub F n c)) extra.1
  have noA (x : ℤ) (hx : x ∈ A) : x ∉ H := by
    simp only [A,before,mem_erase,mem_Icc] at hx
    intro h
    have := lo_le h
    omega
  have noD (x : ℤ) (hx : x ∈ D) : x ∉ K := by
    simp only [D,outside,mem_union,mem_Icc] at hx
    intro h
    have := lo_le h
    have := le_hi h
    omega
  have dis : Disjoint T M := by
    refine disjoint_left.mpr ?_
    intro i hi hm
    have cover := common_opening w f high.le hm
    rcases mem_union.mp hi with ha|hd
    · have hy := (mem_pairs.mp ha).2.1
      simp only [A,before,mem_erase,mem_Icc] at hy
      have := mem_Ioo.mp (cover (mem_Icc.mpr ⟨le_refl _,cross⟩))
      omega
    have hy := (mem_pairs.mp hd).1
    simp only [D,outside,mem_union,mem_Icc] at hy
    have := mem_Ioo.mp (cover (mem_Icc.mpr ⟨cross,le_refl _⟩))
    have := open_start hm
    omega
  have apart : Disjoint (T ∪ M) E := by
    refine disjoint_left.mpr ?_
    intro i hi he
    have touch := extra.2.1 i he
    rcases mem_union.mp hi with ht|hm
    · rcases mem_union.mp ht with ha|hd
      · obtain ⟨h₁,h₂,_⟩ := mem_pairs.mp ha
        exact touch.elim (fun hx => noA _ h₁ (core_sub f f.last hx))
          (fun hx => noA _ h₂ (core_sub f f.last hx))
      obtain ⟨h₁,h₂,_⟩ := mem_pairs.mp hd
      exact touch.elim (fun hx => noD _ h₁ (core_sub f f.first hx))
        (fun hx => noD _ h₂ (core_sub f f.first hx))
    have cover := common_opening w f high.le hm
    rcases touch with hx|hx <;> have := mem_Ioo.mp (cover hx) <;> omega
  have bad : ∀ i ∈ T ∪ M ∪ E, ¬ adj F n c i.1 i.2 := by
    intro i hi he
    rcases mem_union.mp hi with ho|he'
    · rcases mem_union.mp ho with ht|hm
      · rcases mem_union.mp ht with ha|hd
        · obtain ⟨h₁,h₂,_⟩ := mem_pairs.mp ha
          have hs : H ∈ avoids F c := mem_avoids.mpr ⟨hh,(mem_avoids.mp f.last).2⟩
          exact (avoider_cover w hs he).elim (noA _ h₁) (noA _ h₂)
        obtain ⟨h₁,h₂,_⟩ := mem_pairs.mp hd
        have hs : K ∈ avoids F c := mem_avoids.mpr ⟨kh,(mem_avoids.mp f.first).2⟩
        exact (avoider_cover w hs he).elim (noD _ h₁) (noD _ h₂)
      have hI : Ioo i.1 i.2 ∈ avoids F c := mem_avoids.mpr
        ⟨open_mem hm,fun h => lt_asymm (open_start hm) (mem_Ioo.mp h).1⟩
      rcases avoider_cover w hI he with h|h <;> have := mem_Ioo.mp h <;> omega
    exact extra.2.2 i he' he
  have hcount := sorted_edges g _ sub bad
  rw [card_union_of_disjoint apart,card_union_of_disjoint dis,
    card_erase_of_mem w.point,card_board] at hcount
  have he := forbidden_card n w.point rh cross
  have := f.start
  have := f.finish
  rw [show (lo H-2).toNat = (c-1).toNat+p-1 by omega,
      show (c-1).toNat+((n:ℤ)-hi K).toNat = (c-1).toNat+b-1 by omega] at he
  change T.card + _ = _ at he
  unfold M at hcount
  omega

theorem charge (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hk : Y.card = 3) (high : 3 < B.card)
    (extra : Extra F n c H K E) {V : ℕ}
    (other : (avoids (regular F) c).card ≤ (avoids (ordinary F) c).card + V) :
    let l := (c-1).toNat
    40*F.card + 20*((l+p-1).choose 2 + (l+b-1).choose 2 + E.card) ≤
      40*((avoidRows F c).card + V) + 20 + 11*n + 19*(UnequalGap.longRoot F c).card +
      20*(2*(n-1).choose 2 + exceptional n + l.choose 2 + p + b +
        (avoids (ordinary F) c).card) := by
  have split : (regular (through F c)).card ≤ (smallProgressions F 4).card +
      (UnequalGap.longRoot F c).card := by
    apply count_union
    intro S hS
    rcases lt_or_ge S.card 4 with h|h
    · obtain ⟨hf,hap,h3⟩ := mem_regular.mp hS
      exact .inl (mem_filter.mpr ⟨mem_regular.mpr ⟨through_sub F c hf,hap,h3⟩,h⟩)
    exact .inr (mem_filter.mpr ⟨hS,h⟩)
  have g := graph w r hk high
  have ht := UnequalEnd.all_triples w high g
  have hp := larger_pool w f high extra g
  have ho := f.openings w
  have pure := pure_root (w.inside.sub (through_sub F c)) (star_through F c)
  have hr := ProtectedPairs.full_count w.good w.inside w.point
  have he : (ProtectedPairs.singles F c).card ≤ exceptional n :=
    SinglePair.singles_strong w.good w.inside w.point
  have hs := root_split F c
  have hd := partition w r hk
  dsimp only
  omega

end
end Conjectures.Erdos272.Middle.ADCoreDeficit
