module

public import Conjectures.Erdos272.CoprimeCheck

@[expose] public section
namespace Conjectures.Erdos272.ReserveGrid.Plane
open Finset
noncomputable section
open scoped Classical


variable {n i j k l : ℕ}

theorem seg_count (h : i ≤ j) : ((seg i j).card:ℚ) = (j:ℚ) - i := by
  have hx : (seg i j).card + i = j := by
    unfold seg
    rw [Int.card_Ioc]
    omega
  rw [eq_sub_iff_add_eq]
  exact_mod_cast hx

theorem corners (h : i ≤ j) (g : k ≤ l) :
    (tally (seg i j) (seg k l):ℚ) =
    (pref j l:ℚ) + pref i k - pref i l - pref j k := by
  have h1 := seg_split (Nat.zero_le _) h
  have h2 := seg_split (Nat.zero_le _) g
  have e : tally (seg i j) (seg k l) + pref i l + pref j k = pref j l + pref i k := by
    unfold pref
    rw [h1.1,h2.1,split_left h1.2,split_left h1.2,split_right h2.2 (seg i j)]
    simp only [add_assoc,add_left_comm,add_comm]
  rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq,add_right_comm]
  exact_mod_cast e

def diag (S : Block) := (sift (S ×ˢ S)).filter fun p => p.1 = p.2

theorem diag_le (S : Block) : (diag S).card ≤ 2 := by
  have h : diag S ⊆ ({(1,1),(-1,-1)}:Pool) := by
    rintro ⟨x,y⟩ hp
    simp only [diag,mem_filter,mem_sift,mem_product] at hp
    obtain ⟨⟨_,hg⟩,rfl⟩ := hp
    simp only [Int.gcd_eq_natAbs_gcd_natAbs,Nat.gcd_self] at hg
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    omega
  exact (card_le_card h).trans (by decide +kernel)

theorem pair_count (S : Block) :
    tally S S = 2*(sift (pairs S)).card + (diag S).card := by
  let G := sift (S ×ˢ S)
  let H := G.filter (fun p => p.1 ≠ p.2)
  have h : (H.filter fun p => p.1 < p.2) = sift (pairs S) := by
    ext p
    simp only [H,G,mem_sift,mem_filter,mem_product,mem_pairs]
    exact ⟨fun ⟨⟨⟨⟨ha,hb⟩,hc⟩,_⟩,hd⟩ => ⟨⟨ha,hb,hd⟩,hc⟩,
      fun ⟨⟨ha,hb,hd⟩,hc⟩ => ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd.ne⟩,hd⟩⟩
  have h' : (H.filter fun p => ¬ p.1 < p.2).card = (sift (pairs S)).card := by
    apply card_bij' (fun p _ => Prod.swap p) (fun p _ => Prod.swap p)
    · intro p hp
      simp only [H,G,mem_sift,mem_filter,mem_pairs,mem_product,Prod.fst_swap,Prod.snd_swap] at *
      obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := hp
      exact ⟨⟨hb,ha,by omega⟩,(Int.gcd_comm ..).trans hc⟩
    · intro p hp
      simp only [H,G,mem_sift,mem_filter,mem_pairs,mem_product,Prod.fst_swap,Prod.snd_swap] at *
      obtain ⟨⟨ha,hb,hd⟩,hc⟩ := hp
      exact ⟨⟨⟨⟨hb,ha⟩,(Int.gcd_comm ..).trans hc⟩,by omega⟩,by omega⟩
    · simp
    · simp
  have h1 : (diag S).card + H.card = tally S S :=
    card_filter_add_card_filter_not (s:=G) (fun p => p.1 = p.2)
  have h2 := card_filter_add_card_filter_not (s:=H) (fun p => p.1 < p.2)
  rw [h,h'] at h2
  omega

theorem terminal (_h : i ≤ j) (f : j ≤ k) (hi : 1 ≤ i) :
    2*((sift (touching (seg i k) (seg j k))).card:ℚ) =
      (tally (seg i k) (seg i k):ℚ) - tally (seg i j) (seg i j) := by
  have he : sift (pairs (seg i k)) = sift (touching (seg i k) (seg j k)) ∪
      sift (pairs (seg i j)) := by
    ext p
    simp only [mem_union,mem_sift,mem_touching,mem_pairs,seg,mem_Ioc]
    constructor
    · rintro ⟨⟨ha,hb,hc⟩,hd⟩
      by_cases hl : (j:ℤ) < p.2
      · exact Or.inl ⟨⟨⟨ha,hb,hc⟩,Or.inr ⟨hl,hb.2⟩⟩,hd⟩
      · exact Or.inr ⟨⟨⟨ha.1,by omega⟩,⟨hb.1,by omega⟩,hc⟩,hd⟩
    · rintro (⟨⟨h,_⟩,hg⟩|⟨⟨ha,hb,hc⟩,hd⟩)
      · exact ⟨h,hg⟩
      · exact ⟨⟨⟨ha.1,by omega⟩,⟨hb.1,by omega⟩,hc⟩,hd⟩
  have hd : Disjoint (sift (touching (seg i k) (seg j k))) (sift (pairs (seg i j))) := by
    rw [disjoint_left]
    intro p hp hq
    simp only [mem_sift,mem_touching,mem_pairs,seg,mem_Ioc] at hp hq
    omega
  have hz (x : ℕ) : (diag (seg i x)).card = 0 := by
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    rintro ⟨u,v⟩ hp
    simp only [diag,mem_filter,mem_sift,mem_product,seg,mem_Ioc] at hp
    obtain ⟨⟨⟨hu,_⟩,hg⟩,rfl⟩ := hp
    simp only [Int.gcd_eq_natAbs_gcd_natAbs,Nat.gcd_self] at hg
    omega
  rw [pair_count,pair_count,hz,hz,he,card_union_of_disjoint hd]
  push_cast
  ring

end
end Conjectures.Erdos272.ReserveGrid.Plane

