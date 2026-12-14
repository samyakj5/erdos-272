module

public import LeanNext.Compressed
public import LeanNext.GramRank

/-! Lemma 8.4 (lem:compressed) of middle.tex, lines 114–176.
We use the compressed incidence matrix on the actual k-level.
Two different long windows through one row determine a common
unsplit (k−2)-set. Its only possible progression extensions are
those same windows, even when viewed in a different row. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.CompressionRank
open Finset WitnessSplit RankOverlap Compressed
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n k : ℕ} {S T U I J K C : Block}

/-- A progression of at least three points can gain a term without
changing its existing order only at the original step. -/
private theorem extension_step (hc : AP C) (many : 3 ≤ C.card)
    (hs : AP S) (sub : C ⊆ S) (sz : S.card = C.card + 1) :
    step S = step C := by
  have span := hc.line.width
  have wide := hs.line.width_ge (sub (lo_mem hc.ne)) (sub (hi_mem hc.ne))
  rw [sz, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at wide
  have hd : (step S : ℤ) ∣ (step C : ℤ) :=
    Int.natCast_dvd_natCast.mpr (hs.line.dvd_of_subset hc.line sub (by omega))
  have hp := hc.line.pos
  have he := hs.line.pos
  have le := Int.le_of_dvd (by omega : 0 < (step C : ℤ)) hd
  by_contra ne
  have gap := Int.le_of_dvd (by omega : 0 < (step C : ℤ) - step S)
    (dvd_sub hd (dvd_refl _))
  have h₁ := mul_le_mul_of_nonneg_left
    (show 2 * (step S : ℤ) ≤ step C by omega)
    (by omega : (0 : ℤ) ≤ (C.card : ℤ) - 1)
  have h₂ := mul_pos (by omega : (0 : ℤ) < (C.card : ℤ) - 2)
    (by omega : (0 : ℤ) < step S)
  linarith only [span, wide, h₁, h₂]

private theorem fixed_end (hc : AP C) (hs : AP S) (sub : C ⊆ S)
    (sz : S.card = C.card + 1) : lo S = lo C ∨ hi S = hi C := by
  by_contra! bad
  have a : lo S ∉ C := fun h => bad.1 (le_antisymm (lo_le (sub (lo_mem hc.ne))) (lo_le h))
  have b : hi S ∉ C := fun h => bad.2 (le_antisymm (le_hi h) (le_hi (sub (hi_mem hc.ne))))
  have different : lo S ≠ hi S := (card_ge_two.mp (show 2 ≤ S.card by
    have := card_pos.mpr hc.ne
    omega)).ne
  have out : lo S ∉ insert (hi S) C := fun h => (mem_insert.mp h).elim different a
  have bound := card_le_card (insert_subset (lo_mem hs.ne)
    (insert_subset (hi_mem hs.ne) sub))
  rw [card_insert_of_notMem out, card_insert_of_notMem b] at bound
  omega

private theorem same_end (hc : AP C) (many : 3 ≤ C.card)
    (hi₁ : AP I) (hi₂ : AP J) (si : C ⊆ I) (sj : C ⊆ J)
    (ai : I.card = C.card + 1) (aj : J.card = C.card + 1)
    (endpt : lo I = lo J ∨ hi I = hi J) : I = J := by
  have li : Line I (step C) := (extension_step hc many hi₁ si ai) ▸ hi₁.line
  have lj : Line J (step C) := (extension_step hc many hi₂ sj aj) ▸ hi₂.line
  have eq : hi I - lo I = hi J - lo J := by rw [li.width,lj.width,ai,aj]
  exact li.ext lj (by omega) (by omega)

/-- There is no third extension of the (k−2)-term core. -/
theorem two_extensions (hc : AP C) (many : 3 ≤ C.card)
    (ai : AP I) (aj : AP J) (ak : AP K)
    (si : C ⊆ I) (sj : C ⊆ J) (sk : C ⊆ K)
    (ci : I.card = C.card + 1) (cj : J.card = C.card + 1)
    (ck : K.card = C.card + 1) (ne : I ≠ J) : K = I ∨ K = J := by
  have one := same_end hc many ai aj si sj ci cj
  have two := same_end hc many ak ai sk si ck ci
  have three := same_end hc many ak aj sk sj ck cj
  rcases fixed_end hc ai si ci with il|ir
  · rcases fixed_end hc aj sj cj with jl|jr
    · exact False.elim (ne (one (.inl (il.trans jl.symm))))
    rcases fixed_end hc ak sk ck with kl|kr
    · exact .inl (two (.inl (kl.trans il.symm)))
    · exact .inr (three (.inr (kr.trans jr.symm)))
  · rcases fixed_end hc aj sj cj with jl|jr
    · rcases fixed_end hc ak sk ck with kl|kr
      · exact .inr (three (.inl (kl.trans jl.symm)))
      · exact .inl (two (.inr (kr.trans ir.symm)))
    · exact False.elim (ne (one (.inr (ir.trans jr.symm))))

/-- All distinct intersections of length k−1, retaining zero bonuses. -/
def windows (F : Family) (k : ℕ) : Family :=
  ((level F k).biUnion fun X => (level F k).image fun Y => X ∩ Y).filter
    fun D => D.card = k - 1

def through (F : Family) (k : ℕ) (X : Block) : Family :=
  (windows F k).filter fun D => D ⊆ X

def bonus (F : Family) (k : ℕ) (D : Block) : ℕ :=
  (row F k D).card - 1

def correction (F : Family) (k : ℕ) (X : Block) : ℕ :=
  (row F k X).card - (1 + ∑ D ∈ through F k X, bonus F k D)

private theorem size_window (h : I ∈ windows F k) : I.card = k - 1 :=
  (mem_filter.mp h).2

private theorem pair_window (hs : S ∈ level F k) (ht : T ∈ level F k)
    (sz : (S ∩ T).card = k - 1) : S ∩ T ∈ windows F k :=
  mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,hs,mem_image.mpr ⟨T,ht,rfl⟩⟩,sz⟩

private theorem witnesses (hk : 5 ≤ k) (h : I ∈ windows F k) :
    ∃ X ∈ level F k, ∃ Y ∈ level F k, X ≠ Y ∧ X ∩ Y = I := by
  obtain ⟨base,sz⟩ := mem_filter.mp h
  obtain ⟨X,hx,q⟩ := mem_biUnion.mp base
  obtain ⟨Y,hy,eq⟩ := mem_image.mp q
  refine ⟨X,hx,Y,hy,?_,eq⟩
  intro e
  rw [e,inter_self] at eq
  have card := (mem_level.mp hy).2
  rw [eq] at card
  omega

private theorem window_ap (good : Good F) (hk : 5 ≤ k)
    (h : I ∈ windows F k) : AP I := by
  obtain ⟨X,hx,Y,hy,ne,rfl⟩ := witnesses hk h
  exact good (mem_level.mp hx).1 (mem_level.mp hy).1 ne

private theorem unique_window (good : Good F)
    (hs : S ∈ level F k) (ht : T ∈ level F k) (ne : S ≠ T)
    (wi : I ∈ windows F k) (si : I ⊆ S) (ti : I ⊆ T) : S ∩ T = I := by
  have sz := size_window wi
  have small := (level_overlap good hs ht ne).2
  have incl : I ⊆ S ∩ T := fun z hz => mem_inter.mpr ⟨si hz,ti hz⟩
  exact (eq_of_subset_of_card_le incl (by omega)).symm

private theorem neighbor (good : Good F) (hk : 5 ≤ k) (hs : S ∈ level F k)
    (wi : I ∈ windows F k) (si : I ⊆ S) :
    ∃ T ∈ level F k, S ≠ T ∧ S ∩ T = I := by
  obtain ⟨X,hx,Y,hy,ne,eq⟩ := witnesses hk wi
  by_cases same : S = X
  · subst X
    exact ⟨Y,hy,ne,eq⟩
  have ix : I ⊆ X := by rw [← eq]; exact inter_subset_left
  exact ⟨X,hx,same,unique_window good hs hx same wi si ix⟩

private theorem overlap_size (hk : 5 ≤ k) (hs : S ∈ level F k)
    (wi : I ∈ windows F k) (wj : J ∈ windows F k) (si : I ⊆ S) (sj : J ⊆ S)
    (ne : I ≠ J) : (I ∩ J).card = k - 2 := by
  have a := size_window wi
  have b := size_window wj
  have c := (mem_level.mp hs).2
  have union := card_le_card (union_subset si sj)
  have add := card_union_add_card_inter I J
  have lt : (I ∩ J).card < I.card := by
    by_contra! h
    have e : I ∩ J = I := eq_of_subset_of_card_le inter_subset_left h
    have sub : I ⊆ J := by rw [← e]; exact inter_subset_right
    exact ne (eq_of_subset_of_card_le sub (by omega))
  omega

/-- Every window is itself an intersection of two rows, so it cannot
partially cut an unsplit overlap. -/
private theorem no_cut (hk : 5 ≤ k) (ns : ¬ SplitByLevel F k C)
    (wi : I ∈ windows F k) (hit : (C ∩ I).Nonempty) : C ⊆ I := by
  obtain ⟨X,hx,Y,hy,_,rfl⟩ := witnesses hk wi
  obtain ⟨z,hz⟩ := hit
  obtain ⟨hzc,hzxy⟩ := mem_inter.mp hz
  obtain ⟨hzx,hzy⟩ := mem_inter.mp hzxy
  intro w hw
  have eq := column_eq ns hw hzc
  have keep (D : Block) (hd : D ∈ level F k) (h : z ∈ D) : w ∈ D := by
    have hm : D ∈ column F k w := by rw [eq]; exact mem_filter.mpr ⟨hd,h⟩
    exact (mem_filter.mp hm).2
  exact mem_inter.mpr ⟨keep X hx hzx,keep Y hy hzy⟩

/-- If a row has two windows, every row containing their common
core sees only these same two possible windows. -/
theorem two_windows (good : Good F) (ns : Unsplit F k) (hk : 5 ≤ k)
    (hs : S ∈ level F k) (hi : I ∈ through F k S) (hj : J ∈ through F k S)
    (ij : I ≠ J) :
    (row F k S).card = 3 ∧ bonus F k I = 1 ∧ bonus F k J = 1 ∧
    ∀ T ∈ level F k, I ∩ J ⊆ T → ∀ D ∈ through F k T, D = I ∨ D = J := by
  obtain ⟨wi,si⟩ := mem_filter.mp hi
  obtain ⟨wj,sj⟩ := mem_filter.mp hj
  obtain ⟨A,ha,sa,ea⟩ := neighbor good hk hs wi si
  obtain ⟨B,hb,sb,eb⟩ := neighbor good hk hs wj sj
  have ia : I ⊆ A := by rw [← ea]; exact inter_subset_right
  have jb : J ⊆ B := by rw [← eb]; exact inter_subset_right
  have ab : A ≠ B := fun e => ij (ea.symm.trans ((congrArg (fun z => S ∩ z) e).trans eb))
  have core := overlap_size hk hs wi wj si sj ij
  have many : 3 ≤ (I ∩ J).card := by omega
  have apI := window_ap good hk wi
  have apJ := window_ap good hk wj
  have apC := apI.inter apJ (card_pos.mp (by omega))
  have lenI := size_window wi
  have lenJ := size_window wj
  have only (D : Block) (wd : D ∈ windows F k) (sub : I ∩ J ⊆ D) :
      D = I ∨ D = J := by
    have lenD := size_window wd
    exact two_extensions apC many apI apJ (window_ap good hk wd)
      inter_subset_left inter_subset_right sub (by omega) (by omega) (by omega) ij
  have cover : I ∩ J ⊆ A ∩ B := by
    intro z hz
    exact mem_inter.mpr ⟨ia (mem_inter.mp hz).1,jb (mem_inter.mp hz).2⟩
  have far : (A ∩ B).card ≤ k - 2 := by
    by_contra! big
    have small := (level_overlap good ha hb ab).2
    have w := pair_window ha hb (by omega)
    rcases only _ w cover with e|e
    · have ib : I ⊆ B := by rw [← e]; exact inter_subset_right
      exact ij ((unique_window good hs hb sb wi si ib).symm.trans eb)
    · have ja : J ⊆ A := by rw [← e]; exact inter_subset_left
      exact ij (ea.symm.trans (unique_window good hs ha sa wj sj ja))
  have ca : (A ∩ S).card = k - 1 := by rw [inter_comm,ea,lenI]
  have cb : (S ∩ B).card = k - 1 := by rw [eb,lenJ]
  obtain ⟨size,deg,left,right⟩ := path_degree good ns hk ha hs hb ca cb far
  have eq : I ∩ J = A ∩ B := eq_of_subset_of_card_le cover (by omega)
  have uncut : ¬ SplitByLevel F k (I ∩ J) := by
    rw [eq]
    exact ns A ha B hb ab (by omega) far
  refine ⟨deg,?_,?_,?_⟩
  · rw [inter_comm] at left
    rw [bonus,← ea,row_inter hs,left]
  · rw [bonus,← eb,row_inter hs,right]
  intro T ht sub D hd
  obtain ⟨wd,td⟩ := mem_filter.mp hd
  apply only D wd
  apply no_cut hk uncut wd
  have union := card_le_card (union_subset sub td)
  have add := card_union_add_card_inter (I ∩ J) D
  have lenD := size_window wd
  have lenT := (mem_level.mp ht).2
  exact card_pos.mp (by omega)

/-- A single long window always leaves a full unit on the diagonal,
including when it represents only one compressed column. -/
private theorem single_window (good : Good F) (hk : 5 ≤ k)
    (hs : S ∈ level F k) (hi : I ∈ through F k S)
    (only : ∀ D ∈ through F k S, D = I) :
    (row F k S).card = 1 + (∑ D ∈ through F k S, bonus F k D) + 1 ∧
      correction F k S = 1 := by
  have eq : through F k S = {I} := by
    ext D
    rw [mem_singleton]
    exact ⟨only D,fun h => h.symm ▸ hi⟩
  obtain ⟨wi,si⟩ := mem_filter.mp hi
  obtain ⟨T,ht,ne,st⟩ := neighbor good hk hs wi si
  have pos := two_classes good hs ht ne
  have size : (S ∩ T).card = k - 1 := by rw [st,size_window wi]
  have cost := window_degree hk hs ht size
  rw [← row_inter hs,st] at cost
  unfold correction
  rw [eq,sum_singleton,bonus]
  omega

/-- The diagonal residual is nonnegative. Every zero residual has a
positive window whose other incident rows have positive residual. -/
theorem row_data (good : Good F) (ns : Unsplit F k) (hk : 5 ≤ k)
    (many : 2 ≤ (level F k).card) (hs : S ∈ level F k) :
    (row F k S).card =
      1 + (∑ D ∈ through F k S, bonus F k D) + correction F k S ∧
    (correction F k S = 0 →
      ∃ I ∈ windows F k, 0 < bonus F k I ∧ I ⊆ S ∧
      ∀ T ∈ level F k, I ⊆ T → correction F k T = 0 → S = T) := by
  by_cases any : (through F k S).Nonempty
  · obtain ⟨A,ha⟩ := any
    by_cases second : ∃ B ∈ through F k S, A ≠ B
    · obtain ⟨B,hb,ne⟩ := second
      obtain ⟨deg,ba,bb,only⟩ := two_windows good ns hk hs ha hb ne
      obtain ⟨wa,sa⟩ := mem_filter.mp ha
      obtain ⟨wb,sb⟩ := mem_filter.mp hb
      have eq : through F k S = {A,B} := by
        ext D
        rw [mem_insert,mem_singleton]
        refine ⟨only S hs (fun _ hx => sa (mem_inter.mp hx).1) D,?_⟩
        rintro (rfl|rfl)
        · exact ha
        · exact hb
      have total : (∑ D ∈ through F k S, bonus F k D) = 2 := by
        rw [eq,sum_insert (by simpa only [mem_singleton] using ne),sum_singleton,ba,bb]
      constructor
      · unfold correction
        rw [total,deg]
      intro _
      refine ⟨A,wa,by omega,sa,?_⟩
      intro T ht at' dt
      by_contra diff
      have aT : A ∈ through F k T := mem_filter.mpr ⟨wa,at'⟩
      have bT : B ∉ through F k T := by
        intro hit
        exact ne ((unique_window good hs ht diff wa sa at').symm.trans
          (unique_window good hs ht diff wb sb (mem_filter.mp hit).2))
      have lone (D : Block) (hd : D ∈ through F k T) : D = A := by
        rcases only T ht (fun _ hx => at' (mem_inter.mp hx).1) D hd with e|e
        · exact e
        · exact False.elim (bT (e ▸ hd))
      have := (single_window good hk ht aT lone).2
      omega
    · have lone (D : Block) (hd : D ∈ through F k S) : D = A :=
        (not_ne_iff.mp (fun e : A ≠ D => second ⟨D,hd,e⟩)).symm
      obtain ⟨size,diag⟩ := single_window good hk hs ha lone
      rw [diag]
      exact ⟨size,fun h => by omega⟩
  · obtain ⟨T,ht,ne⟩ := exists_mem_ne many S
    have deg := two_classes good hs ht ne.symm
    unfold correction
    rw [not_nonempty_iff_eq_empty.mp any,sum_empty]
    exact ⟨by omega,fun h => by omega⟩

/-- The exact identity of Lemma 8.4 including intermediate overlaps. -/
theorem gram_entry (good : Good F) (ns : Unsplit F k) (hk : 5 ≤ k)
    (many : 2 ≤ (level F k).card) (hs : S ∈ level F k) (ht : T ∈ level F k) :
    (row F k S ∩ row F k T).card =
      1 + (∑ D ∈ windows F k, if D ⊆ S ∧ D ⊆ T then bonus F k D else 0) +
      (if S = T then correction F k S else 0) := by
  by_cases eq : S = T
  · subst T
    rw [inter_self,ite_eq_left (rfl : S = S)]
    simp only [and_self]
    simpa only [through,sum_filter] using (row_data good ns hk many hs).1
  rw [ite_eq_right eq,add_zero]
  by_cases near : (S ∩ T).card = k - 1
  · have win := pair_window hs ht near
    have total : (∑ D ∈ windows F k, if D ⊆ S ∧ D ⊆ T then bonus F k D else 0) =
        bonus F k (S ∩ T) := by
      rw [sum_eq_single (S ∩ T)]
      · rw [ite_eq_left ⟨inter_subset_left,inter_subset_right⟩]
      · intro D hd ne
        apply ite_eq_right
        rintro ⟨sd,td⟩
        exact ne (unique_window good hs ht eq hd sd td).symm
      · exact fun h => False.elim (h win)
    obtain ⟨x,hx,hy⟩ := good.meets (mem_level.mp hs).1 (mem_level.mp ht).1 eq
    have pos : 0 < (row F k S ∩ row F k T).card :=
      card_pos.mpr ⟨column F k x,mem_inter.mpr ⟨(mem_row hs).mpr hx,(mem_row ht).mpr hy⟩⟩
    rw [total,bonus,row_inter hs]
    omega
  · have size := (level_overlap good hs ht eq).2
    have low : (S ∩ T).card ≤ k - 2 := by omega
    rw [row_inter_one good ns hs ht eq low]
    have zero : (∑ D ∈ windows F k, if D ⊆ S ∧ D ⊆ T then bonus F k D else 0) = 0 := by
      apply sum_eq_zero
      intro D hd
      apply ite_eq_right
      rintro ⟨sd,td⟩
      exact near ((congrArg card (unique_window good hs ht eq hd sd td)).trans (size_window hd))
    rw [zero,add_zero]

private theorem support (inside : Inside n F) (hs : S ∈ level F k) :
    row F k S ⊆ columns F n k := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨z,inside (mem_level.mp hs).1 hz,rfl⟩

/-- The compressed row incidence map has trivial kernel over the
integers, including when there is just one row. -/
theorem kernel_zero (good : Good F) (inside : Inside n F) (ns : Unsplit F k)
    (hk : 5 ≤ k) (f : ↥(level F k) → ℤ)
    (hz : ∀ a ∈ columns F n k, GramRank.column (row F k) f a = 0)
    (X : ↥(level F k)) : f X = 0 := by
  by_cases many : 2 ≤ (level F k).card
  · exact GramRank.kernel_zero (W := windows F k) (bon := bonus F k)
      (diag := correction F k) (A := row F k) (U := columns F n k)
      (fun _ hs => support inside hs)
      (fun _ hs _ ht => gram_entry good ns hk many hs ht)
      (fun _ hs => (row_data good ns hk many hs).2) f hz X
  have one : (level F k).card ≤ 1 := by omega
  have size := (mem_level.mp X.property).2
  obtain ⟨z,hzX⟩ := card_pos.mp (show 0 < X.val.card by omega)
  have member := (mem_row X.property).mpr hzX
  have vanish := hz _ (support inside X.property member)
  unfold GramRank.column at vanish
  rw [sum_eq_single X] at vanish
  · rwa [ite_eq_left member] at vanish
  · intro Y _ ne
    exact False.elim (ne (Subtype.ext (card_le_one.mp one _ Y.property _ X.property)))
  · exact fun h => False.elim (h (mem_univ X))

/-- Positive definiteness for integral coefficient vectors. -/
theorem positive (good : Good F) (inside : Inside n F) (ns : Unsplit F k)
    (hk : 5 ≤ k) (f : ↥(level F k) → ℤ)
    (nonzero : ∃ X, f X ≠ 0) :
    0 < ∑ a ∈ columns F n k, (GramRank.column (row F k) f a)^2 := by
  obtain ⟨X,hx⟩ := nonzero
  have nonzeroColumn : ∃ a ∈ columns F n k, GramRank.column (row F k) f a ≠ 0 := by
    by_contra! zero
    exact hx (kernel_zero good inside ns hk f zero X)
  obtain ⟨a,ha,ne⟩ := nonzeroColumn
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨a,ha,sq_pos_of_ne_zero ne⟩

/-- Rank bound in terms of the actual number of distinct columns. -/
theorem rank (good : Good F) (inside : Inside n F) (ns : Unsplit F k)
    (hk : 5 ≤ k) : (level F k).card ≤ (columns F n k).card := by
  by_cases many : 2 ≤ (level F k).card
  · exact GramRank.bound (level F k) (columns F n k) (row F k) (windows F k)
      (bonus F k) (correction F k) (fun _ hs => support inside hs)
      (fun _ hs _ ht => gram_entry good ns hk many hs ht)
      (fun _ hs => (row_data good ns hk many hs).2)
  by_cases h : (level F k).Nonempty
  · obtain ⟨X,hx⟩ := h
    have size := (mem_level.mp hx).2
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < X.card by omega)
    have pos : 0 < (columns F n k).card :=
      card_pos.mpr ⟨column F k z,support inside hx ((mem_row hx).mpr hz)⟩
    omega
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

/-- Both conclusions of Lemma 8.4 on the k-level. -/
theorem incidence (good : Good F) (inside : Inside n F) (ns : Unsplit F k)
    (hk : 5 ≤ k) :
    (level F k).card + (k - 3) * (tripleSteps F n k).card ≤ n ∧
    (regularRows F k).card ≤ 2 * ((n - 1) / (k - 1)) + (tripleSteps F n k).card :=
  ⟨(Nat.add_le_add_right (rank good inside ns hk) _).trans (column_saving good inside ns hk),
    progression_bound good inside ns hk⟩

/-- The numerical coefficient bound following Lemma 8.4 at k=6. -/
theorem six_charge (good : Good F) (inside : Inside n F) (ns : Unsplit F 6) :
    15 * (level F 6).card + 6 * (regularRows F 6).card +
      39 * (tripleSteps F n 6).card ≤ 15 * n + 12 * ((n-1) / 5) := by
  obtain ⟨size,regular⟩ := incidence good inside ns (by decide)
  omega

end
end Conjectures.Erdos272.Middle.CompressionRank
