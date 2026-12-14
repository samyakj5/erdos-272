module

public import Conjectures.Erdos272.FiniteMask

/-! A checked branching and coloring certificate for a bound on compatible families. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Tile

open FiniteMask

variable {n m c k x y z i u f t p j s : ℕ} {E : ℕ → ℕ} {F G : Family}

def Clique (n : ℕ) (E : ℕ → ℕ) (F : Family) : Prop :=
  ∀ ⦃S⦄, S ∈ F → ∀ ⦃T⦄, T ∈ F → S ≠ T →
    code n S ≠ code n T ∧ (E (code n S)).testBit (code n T) = true

theorem Clique.mono (hc : Clique n E F) (h : G ⊆ F) : Clique n E G :=
  fun _ hs _ ht => hc (h hs) (h ht)

def InMask (n c : ℕ) (F : Family) : Prop :=
  ∀ ⦃S⦄, S ∈ F → c.testBit (code n S) = true

def clear (c z : ℕ) : ℕ := c ^^^ (c &&& z)

theorem bit_clear (h : c.testBit i = true) (hz : z.testBit i = false) :
    (clear c z).testBit i = true := by
  simp [clear, Nat.testBit_xor, Nat.testBit_and, h, hz]

theorem not_adjacent (h : c &&& x = 0) (hi : c.testBit i = true) (hj : x.testBit i = true) :
    False := by
  have a := congrArg (fun m => Nat.testBit m i) h
  simp [Nat.testBit_and, hi, hj] at a

/-- The statement passed from each node of a certificate to its parent. -/
def Bound (n : ℕ) (E : ℕ → ℕ) (k c : ℕ) : Prop :=
  ∀ ⦃F⦄, Clique n E F → InMask n c F → F.card ≤ k

theorem branch (i : ℕ)
    (ha : Bound n E k (c &&& E i))
    (hb : Bound n E (k+1) (clear c (1 <<< i))) : Bound n E (k+1) c := by
  intro F hc hm
  by_cases hx : ∃ X ∈ F, code n X = i
  · obtain ⟨X,hX,rfl⟩ := hx
    have hsmall : (F.erase X).card ≤ k := by
      apply ha (hc.mono (erase_subset _ _))
      intro Y hy
      obtain ⟨hne,hY⟩ := mem_erase.mp hy
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hm hY, (hc hX hY hne.symm).2⟩
    have := card_erase_add_one hX
    omega
  push Not at hx
  apply hb hc
  intro X hX
  apply bit_clear (hm hX)
  simp [Nat.one_shiftLeft,Ne.symm (hx X hX)]

def axis (m p : ℕ) : ℕ := ((1 <<< m) - 1) / ((1 <<< (1 <<< p)) + 1)

/-- The lower of the two positions in the p-coordinate. -/
def down (j p : ℕ) : ℕ := clear j (1 <<< p)

def axes (n : ℕ) : Bool :=
  allBelow n fun p => allBelow (2^n) fun j =>
    let r := down j p
    (axis (2^n) p).testBit r && (j == r || j == r + (1 <<< p))

def wide (E : ℕ → ℕ) (i : ℕ) : ℕ := E i ||| (1 <<< i)

def extendsRow (n t : ℕ) (E : ℕ → ℕ) (i : ℕ) : Bool :=
  let m := 2^n
  let c := wide E i
  if i == m-1 then t &&& c == t else
    let p := Nat.log2 (m-1-i)
    let h := i ||| (1 <<< p)
    let lo := E h &&& axis m p
    let f := lo ||| (lo <<< (1 <<< p))
    decide (p < n) && !i.testBit p && decide (i < h) && decide (h < m) && (f &&& c == f)

def fastEdges (n t : ℕ) (E : ℕ → ℕ) : Bool := axes n && allBelow (2^n) (extendsRow n t E)

theorem keep_bit {a b : ℕ} (h : a &&& b = a) (ha : a.testBit i = true) :
    b.testBit i = true := by
  have v := congrArg (fun x => Nat.testBit x i) h
  simpa [ha] using v

theorem wide_bit (h : (wide E i).testBit j = true) (hne : i ≠ j) :
    (E i).testBit j = true := by
  simpa [wide,Nat.one_shiftLeft,hne] using h

theorem up_down (j : ℕ) (hp : i.testBit p = false) :
    (i ||| (1 <<< p)) &&& down j p = i &&& j := by
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases h : p = q
  · subst q; simp [down,clear,hp,Nat.one_shiftLeft]
  · simp [down,clear,h,Nat.one_shiftLeft]

theorem up_down_ne (i j p : ℕ) : i ||| (1 <<< p) ≠ down j p := by
  intro h
  have v := congrArg (fun x => Nat.testBit x p) h
  simp [down,clear,Nat.one_shiftLeft] at v

theorem extend_sound {i j : ℕ} (hf : fastEdges n t E = true)
    (hi : i < 2^n) (hj : j < 2^n) (hne : i ≠ j) (ht : t.testBit (i &&& j) = true) :
    (E i).testBit j = true := by
  have hh := hf
  rw [fastEdges,Bool.and_eq_true] at hh
  have h := allBelow_sound hh.2 hi
  apply wide_bit _ hne
  by_cases hx : i = 2^n - 1
  · subst i
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_of_lt_two_pow hj] at ht
    apply keep_bit _ ht
    simpa [extendsRow] using h
  · simp only [extendsRow,beq_iff_eq,hx,↓reduceIte,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hp,hzero⟩,hup⟩,hlt⟩,hmask⟩ := h
    let p := Nat.log2 (2^n-1-i)
    let l := i ||| (1 <<< p)
    let r := down j p
    have hu := allBelow_sound (allBelow_sound hh.1 hp) hj
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hu
    have hle : r ≤ j := by
      rcases hu.2 with v | v
      · exact v.symm.le
      · exact le_trans (Nat.le_add_right _ _) v.symm.le
    have hy : t.testBit (l &&& r) = true := by
      unfold l r
      rw [up_down j hzero]
      exact ht
    have hr := extend_sound (i := l) (j := r) hf hlt (hle.trans_lt hj) (up_down_ne i j p) hy
    let low := E l &&& axis (2^n) p
    have hl : low.testBit r = true := by
      unfold low
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hr,hu.1⟩
    apply keep_bit hmask
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases hu.2 with v|v
    · exact .inl (v ▸ hl)
    · right
      change (low <<< (1 <<< p)).testBit j = true
      change j = r + (1 <<< p) at v
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,by rw [show j - (1 <<< p) = r by omega]; exact hl⟩
termination_by 2^n - i
decreasing_by omega

theorem fast_sound (ht : table n t = true) (he : fastEdges n t E = true)
    (hr : Bound n E k ((1 <<< (2^n))-1)) (hf : Good F) (hb : Inside n F) : F.card ≤ k := by
  apply hr
  · intro S hs T hT hst
    have hne : code n S ≠ code n T := fun h => hst (code_inj (hb hs) (hb hT) h)
    refine ⟨hne,extend_sound he (code_lt ..) (code_lt ..) hne ?_⟩
    rw [← code_inter]
    exact table_sound ht (Subset.trans inter_subset_left (hb hs)) (hf hs hT hst)
  · intro X _
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact code_lt _ _

/-- The next s vertices form a color class. The input is packed in base 2^n. -/
def paint (n : ℕ) (E : ℕ → ℕ) : ℕ → ℕ → Bool × ℕ
  | 0,_ => (true, 0)
  | s+1,u =>
    let r := paint n E s (u >>> n)
    let i := u &&& ((1 <<< n)-1)
    (r.1 && (r.2 &&& E i == 0), r.2 ||| (1 <<< i))

theorem paint_sound (hc : Clique n E F) (hm : InMask n (paint n E s u).2 F)
    (h : (paint n E s u).1 = true) : F.card ≤ 1 := by
  induction s generalizing F u with
  | zero =>
    exact card_le_one.mpr fun X hx _ _ => by simpa [paint] using hm hx
  | succ s ih =>
    let i := u &&& ((1 <<< n)-1)
    let r := paint n E s (u >>> n)
    have hr : r.1 = true ∧ r.2 &&& E i = 0 := by
      simpa only [paint,Bool.and_eq_true,beq_iff_eq] using h
    have hy : ∀ Y ∈ F, code n Y ≠ i → r.2.testBit (code n Y) = true := by
      intro Y hY hne
      have hm' : (r.2 ||| (1 <<< i)).testBit (code n Y) = true := hm hY
      simpa [Nat.one_shiftLeft, Ne.symm hne] using hm'
    by_cases hx : ∃ X ∈ F, code n X = i
    · obtain ⟨X,hX,he⟩ := hx
      have hsole : ∀ Y ∈ F, X = Y := by
        intro Y hY
        by_contra hne
        obtain ⟨hne',hadj⟩ := hc hX hY hne
        rw [he] at hne' hadj
        exact not_adjacent hr.2 (hy Y hY hne'.symm) hadj
      exact card_le_one.mpr fun Y hY Z hZ => (hsole Y hY).symm.trans (hsole Z hZ)
    push Not at hx
    exact ih (u := u >>> n) hc (fun Y hY => hy Y hY (hx Y hY)) hr.1

/-- Each class is prefixed by its size, packed in the same base. -/
def colors (n : ℕ) (E : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,c,_ => c == 0
  | k+1,c,u =>
    let s := u &&& ((1 <<< n)-1)
    let r := paint n E s (u >>> n)
    r.1 && colors n E k (clear c r.2) (u >>> ((s+1)*n))

theorem colors_sound (hc : Clique n E F) (hm : InMask n c F)
    (h : colors n E k c u = true) : F.card ≤ k := by
  induction k generalizing F c u with
  | zero =>
    simp [colors] at h
    subst c
    have hF : F = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx => by simpa using hm hx
    simp [hF]
  | succ k ih =>
    let s := u &&& ((1 <<< n)-1)
    let r := paint n E s (u >>> n)
    let p : Block → Prop := fun X => r.2.testBit (code n X) = true
    have : DecidablePred p := fun X => inferInstanceAs (Decidable (r.2.testBit (code n X) = true))
    rw [colors, Bool.and_eq_true] at h
    have h1 : (F.filter p).card ≤ 1 :=
      paint_sound (hc.mono (filter_subset _ _)) (fun _ hx => (mem_filter.mp hx).2) h.1
    have h2 : (F.filter (fun X => ¬p X)).card ≤ k := by
      apply ih (hc.mono (filter_subset _ _)) _ h.2
      intro X hx
      obtain ⟨hi,hp⟩ := mem_filter.mp hx
      exact bit_clear (hm hi) (Bool.eq_false_iff.mpr hp)
    have := card_filter_add_card_filter_not (s := F) p
    omega

theorem painted (u : ℕ) (h : colors n E k c u = true) : Bound n E k c :=
  fun _ hc hm => colors_sound hc hm h

end Tile

end
end Conjectures.Erdos272
