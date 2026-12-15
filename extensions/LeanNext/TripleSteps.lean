module

public import LeanNext.TripleEnd

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal, lines 1 through 7
of the required-points table. Every regular member contains a pair
from a common list of at most seven pairs. A step is possible only
if it divides the positive distance of one of these pairs. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleSteps
open Finset WorstPoint TripleCore TripleEnd
open scoped Classical BigOperators
noncomputable section

variable {n d m L : ℕ} {F : Family} {W Y S : Block} {c u a b x y z : ℤ}

def contacts (a b c x y z : ℤ) : Finset (ℤ × ℤ) :=
  {(a,b),(a,c),(b,c),(a,x),(b,y),(c,z),(x,z)}

def hits (P : Finset (ℤ × ℤ)) (S : Block) : Prop :=
  ∃ e ∈ P, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2

theorem size (a b c x y z : ℤ) : (contacts a b c x y z).card ≤ 7 := by
  unfold contacts
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  exact (card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)

theorem frame_hits (hf : Good F) (f : TripleCore.Frame F a b c x y z) (hs : S ∈ F)
    (first : b ∈ S ∨ c ∈ S ∨ x ∈ S)
    (last : x ≠ z ∨ a ∈ S ∨ b ∈ S ∨ c ∈ S) : hits (contacts a b c x y z) S := by
  have second := hit_three hf f.second hs
  have third := hit_three hf f.third hs
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · exact ⟨(a,b),by simp [contacts],ha,hb,f.ab⟩
    by_cases hc : c ∈ S
    · exact ⟨(a,c),by simp [contacts],ha,hc,f.ac⟩
    exact ⟨(a,x),by simp [contacts],ha,(first.resolve_left hb).resolve_left hc,f.ox.1.symm⟩
  by_cases hb : b ∈ S
  · by_cases hc : c ∈ S
    · exact ⟨(b,c),by simp [contacts],hb,hc,f.bc⟩
    exact ⟨(b,y),by simp [contacts],hb,(second.resolve_left ha).resolve_left hc,f.oy.2.1.symm⟩
  have hz := (third.resolve_left ha).resolve_left hb
  by_cases hc : c ∈ S
  · exact ⟨(c,z),by simp [contacts],hc,hz,f.oz.2.2.symm⟩
  exact ⟨(x,z),by simp [contacts],(first.resolve_left hb).resolve_left hc,hz,
    last.resolve_right (by simp [ha,hb,hc])⟩

theorem cover (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) :
    ∃ P : Finset (ℤ × ℤ), P.card ≤ 7 ∧ ∀ S ∈ F, hits P S := by
  rcases TripleCore.equal_three w r hh hk with ⟨pair,a,j,t,f⟩|⟨_,G,gs,a,b,e,x,y,z,f,h⟩
  · refine ⟨_,size a c u j j t,?_⟩
    intro S hs
    obtain ⟨v,hv,hit⟩ := w.good.hits pair hs ⟨c,by simp⟩
    rw [mem_insert,mem_singleton] at hv
    apply frame_hits w.good f hs
    · rcases hv with rfl|rfl
      · exact .inl hit
      exact .inr (.inl hit)
    rcases hv with rfl|rfl
    · exact .inr (.inr (.inl hit))
    exact .inr (.inr (.inr hit))
  refine ⟨_,size a b e x y z,?_⟩
  intro S hs
  refine frame_hits w.good (f.enlarge gs) hs (hit_three w.good (gs h.1) hs) ?_
  rcases h.2 with q|q|q
  · exact .inr (hit_three w.good (gs q.2.2.2) hs)
  · exact .inl q.2.2
  exact .inl q.2.2.1

def distance (e : ℤ × ℤ) := (e.2-e.1).natAbs

theorem gaps (w : Witness F n c W) (r : Second F c u Y) (hh : W.card = 3)
    (hk : Y.card = 3) : ∃ D ⊆ Icc 1 (n-1), D.card ≤ 7 ∧
      ∀ S ∈ regular F, ∃ g ∈ D, step S ∣ g := by
  obtain ⟨P,small,hp⟩ := cover w r hh hk
  refine ⟨P.image distance ∩ Icc 1 (n-1),inter_subset_right,
    (card_le_card inter_subset_left).trans (card_image_le.trans small),?_⟩
  intro S hs
  have sub := regular_sub _ hs
  obtain ⟨e,he,left,right,ne⟩ := hp S sub
  have x := mem_board.mp (w.inside sub left)
  have y := mem_board.mp (w.inside sub right)
  have top : distance e ∈ Icc 1 (n-1) := by rw [mem_Icc,distance]; omega
  exact ⟨distance e,mem_inter.mpr ⟨mem_image_of_mem _ he,top⟩,
    Int.natCast_dvd.mp ((mem_regular.mp hs).2.1.line.divides left right)⟩

theorem by_step (w : Witness F n c W) :
    (regular F).card ≤ ∑ d ∈ Icc 1 ((n-1)/2), (longProgressions F 3 d).card := by
  apply count_cover (longProgressions F 3)
  intro S hs
  have line := (mem_regular.mp hs).2.1.line
  have many := (mem_regular.mp hs).2.2
  have width := (line.bounds (w.inside (regular_sub _ hs))).2.2
  have top : step S ≤ (n-1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [Nat.mul_comm]
    have := Nat.mul_le_mul_right (step S) (show 2 ≤ S.card-1 by omega)
    omega
  exact ⟨step S,mem_Icc.mpr ⟨line.pos,top⟩,
    mem_filter.mpr ⟨mem_byStep.mpr ⟨hs,rfl⟩,many⟩⟩

def charge (f : ℕ → ℕ) (g d : ℕ) := if d ∣ g then f d else 0

def Fits (n L : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ d ∈ Icc 1 ((n-1)/2), f d ≤ stepCost (n-1) d) ∧
  ∀ g ∈ Icc 1 (n-1), ∑ d ∈ Icc 1 ((n-1)/2), charge f g d ≤ L

set_option maxHeartbeats 1000000 in
theorem weighted (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) {f : ℕ → ℕ} (fit : Fits n L f) :
    (regular F).card + ∑ d ∈ Icc 1 ((n-1)/2), f d ≤ apCost n + 7*L := by
  obtain ⟨D,sub,small,rows⟩ := gaps w r hh hk
  have each (d : ℕ) (hd : d ∈ Icc 1 ((n-1)/2)) :
      (longProgressions F 3 d).card + f d ≤ stepCost (n-1) d + ∑ g ∈ D, charge f g d := by
    by_cases pos : 0 < (longProgressions F 3 d).card
    · obtain ⟨S,hs⟩ := card_pos.mp pos
      obtain ⟨reg,eq⟩ := mem_byStep.mp (mem_filter.mp hs).1
      obtain ⟨g,hg,div⟩ := rows S reg
      rw [eq] at div
      have base := TripleEnd.step_price (d := d) w (mem_Icc.mp hd).1
      have term := single_le_sum (f := fun i => charge f i d)
        (fun _ _ => Nat.zero_le _) hg
      rw [charge,ite_eq_left div] at term
      exact Nat.add_le_add base term
    have := fit.1 d hd
    omega
  have total := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_comm] at total
  have spent : (∑ g ∈ D, ∑ d ∈ Icc 1 ((n-1)/2), charge f g d) ≤ 7*L := by
    calc
      _ ≤ ∑ _g ∈ D, L := sum_le_sum (fun g hg => fit.2 g (sub hg))
      _ = D.card * L := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right L small
  have reg := by_step w
  rw [apCost,prefix_eq]
  omega

end
end Conjectures.Erdos272.Middle.TripleSteps
