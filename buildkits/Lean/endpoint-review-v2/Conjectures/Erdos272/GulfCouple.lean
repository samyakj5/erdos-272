module

public import Conjectures.Erdos272.GulfPer
public import Conjectures.Erdos272.SleetHere
public import Conjectures.Erdos272.SleetPer

/-! Combine point degrees, one-sided fringes, and the original column estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Sleet.GulfRate
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}

open Atoll (Valid zone Account below_main lower_labels fanBound fan_rate)
set_option maxRecDepth 5000
open Reach
open Crest (floorPay blank)
open Hit (Base laterG witness_fan column_fan norm_later)
open AtollReach.GulfRate (width chargeAt labels_stripe firstWidth)
variable {lo hi C v R : ℕ}

def columnCost (N M k s Δ d lo hi u v : ℕ) : ℕ :=
  (if 1<v then chargeAt N u k s Δ M d lo hi 1 else 0) +
  up ((running (fun j => width N u k s Δ M d lo hi (j+2)) (v-2)+s*v)*unit) N

def outerCost (N M k H s Δ d lo hi u v C : ℕ) : ℕ :=
  let b := running (width N u k s Δ M d lo hi) v
  let q := running (fun j => width N u k s Δ M d lo hi (j+1)) (v-1)
  let g := laterG N k s H d v
  max (Atoll.paySmall N d s v b q g (floorPay N k s d lo)) (Atoll.payLarge N s b g C)

theorem firstPair (hb : Pine.Band n A α β) (hs : 0 < s) (l : Data n k A G a)
    (h : Batch n k s d (zone n k s d A a) F) (hf : F ⊆ G)
    (hn : 300 ≤ N) (hN : N ≤ n) (hQ : n ≤ M) (hr : Valid Δ α β u)
    (hq : 0 < M) (hi' : d*n ≤ M*d) (hp : 0 < d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hv : ∀ x z, (fans (here F core x) z).card ≤ v) (x y : ℤ) :
    (touch (here F core x) (zone n k s d A a ∩ stripe n d y)).card ≤
      min (running (width N u k s Δ M d α β) v)
        ((zone n k s d A a).card/d + 2 +
          running (fun j => width N u k s Δ M d α β (j+1)) (v-1)) := by
  let U := here F core x
  have hu' : U ⊆ F := filter_subset ..
  have he : column U d x = U := by
    refine Subset.antisymm (column_sub ..) ?_
    intro S hS
    exact mem_column.mpr ⟨hS,(mem_column.mp (h.entry (hu' hS) (mem_filter.mp hS).2)).2⟩
  have hw (w z : ℤ) : (fans (column U d w) z).card ≤ v :=
    (card_le_card (Cedar.fans_sub (column_sub ..) z)).trans (hv x z)
  have hh := h.sub hu'
  have hl := labels_stripe hb hs l hh (hu'.trans hf) hn hN hQ hr hq hi' hp hu rfl hw x y
  have ht := firstWidth hb hs l hh (hu'.trans hf) hn hN hQ hr hq hi' hp hu hw x y
  rw [he] at hl ht
  exact le_min hl ht

def together (N M k H s Δ d lo hi u v C : ℕ) : ℕ :=
  let b := running (width N u k s Δ M d lo hi) (min v 2)
  let q := running (fun j => width N u k s Δ M d lo hi (j+1)) (min v 2-1)
  let g := laterG N k s H d v
  if v ≤ 2 then outerCost N M k H s Δ d lo hi u v C else
    min (outerCost N M k H s Δ d lo hi u v C)
      (max (paySmall N d s (min v 2) b q g (floorPay N k s d lo)) (payLarge N s b g C))

def coupled (N M k H s Δ d lo hi u : ℕ) (prev : ℕ × ℕ) : ℕ × ℕ :=
  let b := per N k H s Δ M d lo hi u prev.1
  let v := Trestle.fee k s d M Δ lo
  if 14<v then (b,b) else
    let C := prev.2+columnCost N M k s Δ d lo hi u v
    let J := min b (together N M k H s Δ d lo hi u v C)
    (J,min J C)

theorem account_step {pr : ℕ × ℕ} (hroom : Valid Δ lo hi u) (haveN : 300 ≤ N)
    (hb : Pine.Band n A lo hi) (l : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hs : 0 < s)
    (hg : Batch n k s d (zone n k s d A a) (atStep G s d))
    (hp : Account n d s (running (Atoll.labels n k d A a) s) G pr) :
    Account n d (s+1) (running (Atoll.labels n k d A a) s+(zone n k s d A a).card)
      G (coupled N M k H s Δ d lo hi u pr) := by
  have hN : 150 ≤ N := by omega
  have hq : 0 < M := by omega
  have hi' : d*n ≤ M*d := (Nat.mul_le_mul_left d hM).trans_eq (mul_comm ..)
  have hf : atStep G s d ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have prior := per_step hroom haveN hb l hH hD hN hn hM hq hi' hu hs hg hp.1
  unfold coupled
  dsimp only
  split
  · exact ⟨prior,fun x => (Nat.mul_le_mul_right unit (below_main d (s+1) G x)).trans prior⟩
  have hd := hg.step_pos
  let v := Trestle.fee k s d M Δ lo
  let w := min (min (n/length k s) (2*H)) (min d H*v)
  have ha : 0 < length k s := by unfold length; have := hg.long; omega
  have hv : ∀ x z, (fans (column (atStep G s d) d x) z).card ≤ v :=
    fun x z => Trestle.fee_le l hg hf hM (by omega) hu hb.low x z
  have hw (z : ℤ) : (fans (atStep G s d) z).card ≤ w := le_min
    (le_min (batch_g hg z) (witness_fan hg (hD.sub hf) z))
    (column_fan hg (hD.sub hf) hv z)
  have hw' : w*unit ≤ laterG N k s H d v*n := norm_later ha hN hn H d v
  let Y := running (Atoll.labels n k d A a) s
  let Z := zone n k s d A a
  let C := pr.2 + columnCost N M k s Δ d lo hi u v
  have hc (x : ℤ) : running (fun j => (column (atStep G j d) d x).card) (s+1)*unit ≤
      (Y+Z.card)*unit+C*n := by
    have hh := AtollReach.GulfRate.column_cap hb hs l hg hf haveN hn hM hroom hq hi' hd hu rfl hv x
    have hr := (up_ge (a:=(running (fun j => width N u k s Δ M d lo hi (j+2)) (v-2)+s*v)*unit)
      (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn)
    rw [running]
    unfold Y Z C columnCost
    linarith only [hh,hr,hp.2 x]
  have hj := Atoll.payBoth hg hw hv
    (AtollReach.GulfRate.labels_stripe hb hs l hg hf haveN hn hM hroom hq hi' hd hu rfl hv)
    (AtollReach.GulfRate.firstWidth hb hs l hg hf haveN hn hM hroom hq hi' hd hu hv)
    (by omega) hn hw' (lower_labels hb hn hg.long) hc
  have hm : running (fun j => (atStep G j d).card) (s+1)*unit ≤
      (Y+Z.card)*unit + min (per N k H s Δ M d lo hi u pr.1) (together N M k H s Δ d lo hi u v C)*n := by
    rw [min_mul_of_nonneg _ _ (Nat.zero_le n),← min_add_add_left]
    refine le_min prior ?_
    unfold together
    dsimp only
    split
    · exact hj
    rw [min_mul_of_nonneg _ _ (Nat.zero_le n),← min_add_add_left]
    let vx := two_fans hg hv
    have hx := firstPair hb hs l hg hf haveN hn hM hroom hq hi' hd hu vx
    exact le_min hj (payBoth hg hw vx (fun x y => (hx x y).trans (min_le_left ..))
      (fun x y => (hx x y).trans (min_le_right ..)) (by omega) hn hw' (lower_labels hb hn hg.long) hc)
  refine ⟨hm,fun x => ?_⟩
  dsimp only
  rw [min_mul_of_nonneg _ _ (Nat.zero_le n),← min_add_add_left]
  exact le_min ((Nat.mul_le_mul_right unit (below_main d (s+1) G x)).trans hm) (hc x)

def roll (N M k H Δ lo hi u i : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | s+1 => if s=0 ∨ M/(k-s-1) < i then (0,0) else
    coupled N M k H s Δ i lo hi u (roll N M k H Δ lo hi u i s)

theorem rolling (hroom : Valid Δ lo hi u) (haveN : 300 ≤ N)
    (hb : Pine.Band n A lo hi) (l : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hn : N ≤ n) (hM : n ≤ M) (hd : 0 < d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1) :
    Account n d t (running (Atoll.labels n k d A a) t) G (roll N M k H Δ lo hi u d t) := by
  induction t with
  | zero => simp [Account,running,roll]
  | succ s ih =>
    have hse : 3*s+2 ≤ k := by omega
    by_cases he : s=0 ∨ n/(k-s-1) < d
    · have hz := blank l hse he
      have hx (x : ℤ) := (below_main d (s+1) G x).trans hz.le
      exact ⟨by rw [hz,zero_mul]; exact Nat.zero_le _, fun x => by
        rw [Nat.eq_zero_of_le_zero (hx x),zero_mul]; exact Nat.zero_le _⟩
    have h₁ : ¬(s=0 ∨ M/(k-s-1) < d) := by
      have : n/(k-s-1) ≤ M/(k-s-1) := Nat.div_le_div_right hM
      omega
    have hEq : running (Atoll.labels n k d A a) (s+1) =
        running (Atoll.labels n k d A a) s + (zone n k s d A a).card := by
      rw [running]
      exact congrArg (running (Atoll.labels n k d A a) s + ·) (ite_eq_right he)
    rw [roll,ite_eq_right h₁,hEq]
    exact account_step hroom haveN hb l hH hD hn hM hu (by omega)
      (Atoll.make l hse hd) (ih (by omega))


end ShortBound.Sleet.GulfRate
end
end Conjectures.Erdos272

