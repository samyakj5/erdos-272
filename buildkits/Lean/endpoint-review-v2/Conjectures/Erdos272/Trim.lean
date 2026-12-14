module

public import Conjectures.Erdos272.Far

/-! Packing the long progressions of different members with a common exception. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {P Q : Block} {t r : ℕ}

def trim (P : Block) (d r : ℕ) : Block :=
  P.filter fun x => lo P + (r:ℤ)*d ≤ x

@[simp] theorem mem_trim : x ∈ trim P d r ↔ x ∈ P ∧ lo P + (r:ℤ)*d ≤ x := mem_filter

theorem trim_size (hp : Line P d) (r : ℕ) :
    P.card ≤ (trim P d r).card + r := by
  let A := P.filter fun x => ¬ lo P + (r:ℤ)*d ≤ x
  have he : P.card = (trim P d r).card + A.card :=
    (card_filter_add_card_filter_not (s := P) (fun x => lo P + (r:ℤ)*d ≤ x)).symm
  rw [he]
  apply Nat.add_le_add_left
  apply le_trans _ (le_of_eq (card_range r))
  apply count_cert (fun x (i : ℕ) => lo P + i*(d:ℤ) = x)
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨j,_,he⟩ := hp.exact
    have hx'' := (Finset.ext_iff.mp he _).mp hx
    obtain ⟨i,_,hi⟩ := mem_seqAP.mp hx''
    refine ⟨i,mem_range.mpr ?_,hi⟩
    by_contra! h
    exact hx' (hi ▸ add_le_add_right
      (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (Int.natCast_nonneg d)) _)
  · exact fun _ _ _ _ _ _ h k => h.symm.trans k

theorem trim_start (hp : Line P d) (hx : x ∈ trim P d r) :
    x-(r:ℤ)*d ∈ P := by
  obtain ⟨hx,hh⟩ := mem_trim.mp hx
  rw [hp.mem_iff hx]
  have := le_hi hx
  have h : 0 ≤ (r:ℤ)*d := by positivity
  exact ⟨by omega,by omega,⟨-(r:ℤ),by ring⟩⟩

theorem gap_points (hp : Line P d) (hq : Line Q e) (hq' : Q ⊆ S)
    (hx : x ∈ P) (hx' : x ∈ Q) (hy' : x-(r:ℤ)*d ∈ Q)
    (he : e ∣ d) (hlt : e < d) : r ≤ (S \ P).card := by
  rw [← card_range r]
  have hd : (0:ℤ) < d := by omega
  apply count_inj (fun (i : ℕ) => x-(i:ℤ)*d-e)
  · intro i hi
    have hh := mem_range.mp hi
    have h1 := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ r by omega) hd.le
    have h2 : 0 ≤ (i:ℤ)*d := by positivity
    apply mem_sdiff.mpr
    constructor
    · apply hq'
      rw [hq.mem_iff hx']
      have hl := lo_le hy'
      have hr := le_hi hx'
      have h3 : (e:ℤ) ∣ (i:ℤ)*d := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr he) _
      exact ⟨by linarith,by linarith,by
        rw [show x-(i:ℤ)*d-e-x = -((i:ℤ)*d)-e by ring]
        exact dvd_sub (dvd_neg.mpr h3) (dvd_refl _)⟩
    intro hv
    have he' : (d:ℤ) ∣ e := by
      have h := dvd_sub (hp.divides hv hx) (dvd_mul_left (d:ℤ) (i:ℤ))
      convert h using 1
      ring
    exact hlt.not_ge (Nat.le_of_dvd hq.pos (Int.natCast_dvd_natCast.mp he'))
  · intro i _ j _ he
    have hij := mul_right_cancel₀ hd.ne' (show (i:ℤ)*d = (j:ℤ)*d by omega)
    omega

theorem trim_disjoint (hf : Good F) (hs : S ∈ F) (ht : T ∈ F)
    (hp : Longest S P) (hp' : Line P d) (hq : Line Q d)
    (hsmall : (S \ P).card < r) (hz : z ∈ S \ P) (hz' : z ∈ T)
    (hu : Q ⊆ T) (hx : x ∈ trim P d r) (hx' : x ∈ trim Q d r) :
    S = T := by
  by_contra hne
  obtain ⟨e,he⟩ := hf hs ht hne
  have xs := (mem_trim.mp hx).1
  have xt := (mem_trim.mp hx').1
  have ys := trim_start hp' hx
  have yt := trim_start hq hx'
  have ha : x ∈ S ∩ T := mem_inter.mpr ⟨hp.sub xs,hu xt⟩
  have hb : x-(r:ℤ)*d ∈ S ∩ T := mem_inter.mpr ⟨hp.sub ys,hu yt⟩
  have hl : x-(r:ℤ)*d < x := by
    have hr : 0 < r := Nat.zero_lt_of_lt hsmall
    have := hp'.pos
    exact sub_lt_self _ (by positivity)
  have hc : x-d ∈ S ∩ T := mem_inter.mpr
    ⟨hp.sub (hp'.prev ys xs hl),hu (hq.prev yt xt hl)⟩
  have hd : e ∣ d := Int.natCast_dvd_natCast.mp (by simpa using he.divides hc ha)
  rcases eq_or_lt_of_le (Nat.le_of_dvd hp'.pos hd) with rfl|hlt
  · exact (mem_sdiff.mp hz).2 (hp.no_extend hp' he inter_subset_left xs ha
      (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,hz'⟩))
  exact hsmall.not_ge (gap_points hp' he inter_subset_left xs ha hb hd hlt)

end
end Conjectures.Erdos272
