module

public import Lean272.RankOverlap

/-! The first alternative of ledger6.tex and the size-six table in overlap.tex.
This file selects actual witnesses. It does not assume that every intermediate
overlap splits, or that splitting a five-overlap forces the first alternative.
The ordinary short-count lemma and the numerical prices are separate inputs. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PierModes
open Finset WorstPoint WitnessSplit RankOverlap
open scoped Classical

variable {n i a : ℕ} {F G : Family} {c u x y z : ℤ} {B Y S T I : Block}

def shorts (F : Family) : Family := F.filter (fun X => X.card < 6)

theorem mem_shorts : S ∈ shorts F ↔ S ∈ F ∧ S.card < 6 := mem_filter

/-- The first two rows of D use an ordinary overlap. Positive a means
the common part was split by an actual six-member, as required by D'. -/
def Hit (F : Family) (I : Block) (a : ℕ) : Prop :=
  a = 0 ∨ (0 < a ∧ a < I.card ∧ ∃ W ∈ level F 6, (I ∩ W).card = a)

/-- The two exceptional common-core cases keep the actual short family
and its incidence restriction. The final two indices of Row are the program
index and number of positions in the initial hit, respectively. -/
inductive Row (n : ℕ) (F : Family) (S T : Block) : ℕ → ℕ → Prop where
  | two : S.card = 2 → T.card = 6 → (S ∩ T).card = 1 → Row n F S T 20 0
  | three : S.card = 3 → T.card = 6 → (S ∩ T).card ≤ 2 → Row n F S T 30 0
  | four : S.card = 4 → T.card = 6 → (S ∩ T).card ≤ 2 →
      (shorts F).card = 1 → Row n F S T 41 0
  | otherFour : S.card = 4 → (T.card = 4 ∨ T.card = 5) →
      2 ≤ (S ∩ T).card → (S ∩ T).card ≤ 3 → Row n F S T 42 0
  | coreFour : S.card = 4 → T.card = 6 → (S ∩ T).card ≤ 2 →
      AP S → (∀ X ∈ shorts F, S ⊆ X) →
      2 ≤ (shorts F).card → (shorts F).card ≤ n - 3 → Row n F S T 43 0
  | five : S.card = 5 → T.card = 6 → (S ∩ T).card ≤ 3 →
      (shorts F).card = 1 → Row n F S T 51 0
  | otherFive : S.card = 5 → T.card = 5 →
      2 ≤ (S ∩ T).card → (S ∩ T).card ≤ 3 → Row n F S T 52 0
  | fewFive : S.card = 5 → T.card = 5 → (S ∩ T).card = 4 →
      (shorts F).card ≤ 6 → Row n F S T 53 0
  | coreFive {b : ℕ} : S.card = 5 → T.card = 5 → (S ∩ T).card = 4 →
      (∀ X ∈ shorts F, S ∩ T ⊆ X) → 6 < (shorts F).card →
      (shorts F).card ≤ n - 4 → 0 < b → b < 4 → Row n F S T 54 b
  | split {b : ℕ} : S.card = 6 → T.card = 6 →
      2 ≤ (S ∩ T).card → (S ∩ T).card ≤ 4 → 0 < b → b < (S ∩ T).card →
      Row n F S T (60 + (S ∩ T).card) b

def Active (n : ℕ) (F : Family) (i : ℕ) : Prop :=
  ∃ S ∈ F, ∃ T ∈ F, S ≠ T ∧ NoShort F S.card ∧
    ∃ a, Row n F S T i a ∧ Hit F (S ∩ T) a

/-- Three points in a progression with exactly three terms. -/
theorem triple_eq (ap : AP S) (size : S.card = 3)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x + y = 2*z ∨ x + z = 2*y ∨ y + z = 2*x := by
  have ordered {b d e : ℤ} (hb : b ∈ S) (hd : d ∈ S) (he : e ∈ S)
      (hbd : b < d) (hde : d < e) : b + e = 2*d := by
    have top := ap.line.width_ge hb he
    rw [size, show ((↑(3 : ℕ) : ℤ) - 1) = 2 by decide] at top
    have := ap.line.sep hb hd hbd
    have := ap.line.sep hd he hde
    omega
  rcases lt_or_gt_of_ne hxy with h | h
  · rcases lt_or_gt_of_ne hxz with l | l
    · rcases lt_or_gt_of_ne hyz with r | r
      · exact Or.inr (Or.inl (ordered hx hy hz h r))
      · exact Or.inl (ordered hx hz hy l r)
    · have := ordered hz hx hy l h
      omega
  · rcases lt_or_gt_of_ne hyz with l | l
    · rcases lt_or_gt_of_ne hxz with r | r
      · exact Or.inr (Or.inr (ordered hy hx hz h r))
      · have := ordered hy hz hx l r
        omega
    · have := ordered hz hy hx l h
      omega

/-- An off-centre deletion of a four-set leaves a crooked triple.
The three candidate triples through c cannot all be progressions. -/
theorem erase_four (size : S.card = 4) (hc : c ∈ S) :
    ∃ x ∈ S, x ≠ c ∧ ¬ AP (S.erase x) := by
  by_contra! all
  have hc' := card_erase_add_one hc
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S.erase c).card by omega)
  have hx' := card_erase_add_one hx
  obtain ⟨y,z,hyz,he⟩ := card_eq_two.mp
    (show ((S.erase c).erase x).card = 2 by omega)
  obtain ⟨hyx,hy⟩ := mem_erase.mp (show y ∈ (S.erase c).erase x by rw [he]; simp)
  obtain ⟨hzx,hz⟩ := mem_erase.mp (show z ∈ (S.erase c).erase x by rw [he]; simp)
  obtain ⟨hxc,hsx⟩ := mem_erase.mp hx
  obtain ⟨hyc,hsy⟩ := mem_erase.mp hy
  obtain ⟨hzc,hsz⟩ := mem_erase.mp hz
  have xy := triple_eq (all z hsz hzc) (by rw [card_erase_of_mem hsz,size])
    (mem_erase.mpr ⟨hzc.symm,hc⟩) (mem_erase.mpr ⟨hzx.symm,hsx⟩)
    (mem_erase.mpr ⟨hyz,hsy⟩) hxc.symm hyc.symm hyx.symm
  have xz := triple_eq (all y hsy hyc) (by rw [card_erase_of_mem hsy,size])
    (mem_erase.mpr ⟨hyc.symm,hc⟩) (mem_erase.mpr ⟨hyx.symm,hsx⟩)
    (mem_erase.mpr ⟨hyz.symm,hsz⟩) hxc.symm hzc.symm hzx.symm
  have yz := triple_eq (all x hsx hxc) (by rw [card_erase_of_mem hsx,size])
    (mem_erase.mpr ⟨hxc.symm,hc⟩) (mem_erase.mpr ⟨hyx,hsy⟩)
    (mem_erase.mpr ⟨hzx,hsz⟩) hyc.symm hzc.symm hyz
  omega

/-- On five points, erase either of two interior points other than c.
Equal endpoints and cardinalities would force equal progressions. -/
theorem erase_five (size : S.card = 5) (c : ℤ) :
    ∃ x ∈ S, x ≠ c ∧ ¬ AP (S.erase x) := by
  by_contra! all
  let A : Block := {c, lo S, hi S}
  have small : A.card ≤ 3 :=
    (card_insert_le ..).trans (Nat.add_le_add_right
      ((card_insert_le ..).trans (by simp)) 1)
  have hs := card_sdiff_add_card_inter S A
  have ht : (S ∩ A).card ≤ A.card := card_le_card inter_subset_right
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S \ A).card by omega)
  obtain ⟨y,hy,hne⟩ := exists_mem_ne (show 2 ≤ (S \ A).card by omega) x
  have ne : S.Nonempty := card_pos.mp (by omega)
  have each {z : ℤ} (hz : z ∈ S \ A) :
      AP (S.erase z) ∧ (S.erase z).card = 4 ∧
      lo (S.erase z) = lo S ∧ hi (S.erase z) = hi S := by
    obtain ⟨hmem,hout⟩ := mem_sdiff.mp hz
    have h₁ : lo S ∈ S.erase z :=
      mem_erase.mpr ⟨fun e => hout (by simp [A, ← e]),lo_mem ne⟩
    have h₂ : hi S ∈ S.erase z :=
      mem_erase.mpr ⟨fun e => hout (by simp [A, ← e]),hi_mem ne⟩
    have ap := all z hmem (fun e => hout (by simp [A,e]))
    exact ⟨ap, by rw [card_erase_of_mem hmem,size],
      le_antisymm (lo_le h₁) (lo_le (mem_erase.mp (lo_mem ap.ne)).2),
      le_antisymm (le_hi (mem_erase.mp (hi_mem ap.ne)).2) (le_hi h₂)⟩
  obtain ⟨ax,cx,lx,ux⟩ := each hx
  obtain ⟨ay,cy,ly,uy⟩ := each hy
  have wx := ax.line.width
  have wy := ay.line.width
  rw [cx,lx,ux,show ((↑(4 : ℕ) : ℤ) - 1) = 3 by decide] at wx
  rw [cy,ly,uy,show ((↑(4 : ℕ) : ℤ) - 1) = 3 by decide] at wy
  have eq : step (S.erase x) = step (S.erase y) := by omega
  have line := ax.line
  rw [eq] at line
  have same := line.ext ay.line (lx.trans ly.symm) (ux.trans uy.symm)
  have mem : y ∈ S.erase x := mem_erase.mpr ⟨hne,(mem_sdiff.mp hy).1⟩
  rw [same] at mem
  exact (mem_erase.mp mem).1 rfl

/-- Seven five-sets pairwise meeting in four have a common four-set.
Choose a point z outside the union of two fixed members. Deleting z
from any member containing it must give their intersection. -/
theorem common_four (size : ∀ X ∈ G, X.card = 5)
    (meet : ∀ X ∈ G, ∀ W ∈ G, X ≠ W → (X ∩ W).card = 4)
    (big : 6 < G.card) (hs : S ∈ G) (ht : T ∈ G) (hne : S ≠ T) :
    ∀ X ∈ G, S ∩ T ⊆ X := by
  have si := meet S hs T ht hne
  have su : (S ∪ T).card = 6 := by
    have := card_union_add_card_inter S T
    have := size S hs
    have := size T ht
    omega
  have outside : ∃ W ∈ G, ∃ z ∈ W, z ∉ S ∪ T := by
    by_contra! h
    have sub : G ⊆ (S ∪ T).powersetCard 5 := by
      intro W hw
      exact mem_powersetCard.mpr ⟨fun z hz => h W hw z hz, size W hw⟩
    have small := card_le_card sub
    rw [card_powersetCard,su,show Nat.choose 6 5 = 6 by decide] at small
    omega
  obtain ⟨W,hw,z,hz,hout⟩ := outside
  have del {X D : Block} (hx : X ∈ G) (hd : D ∈ G) (hzx : z ∈ X) (hzd : z ∉ D) :
      X.erase z ⊆ D := by
    have ne : X ≠ D := fun e => hzd (e ▸ hzx)
    have sub : X ∩ D ⊆ X.erase z := by
      intro v hv
      obtain ⟨h1,h2⟩ := mem_inter.mp hv
      exact mem_erase.mpr ⟨fun e => hzd (e ▸ h2),h1⟩
    have eq : X ∩ D = X.erase z :=
      eq_of_subset_of_card_le sub (by rw [card_erase_of_mem hzx,size X hx,meet X hx D hd ne])
    rw [← eq]
    exact inter_subset_right
  have part {X : Block} (hx : X ∈ G) (hzx : z ∈ X) : X.erase z = S ∩ T := by
    have ps := del hx hs hzx (fun h => hout (mem_union.mpr (.inl h)))
    have pt := del hx ht hzx (fun h => hout (mem_union.mpr (.inr h)))
    exact eq_of_subset_of_card_le (subset_inter ps pt)
      (by rw [si,card_erase_of_mem hzx,size X hx])
  intro X hx
  by_cases inX : z ∈ X
  · rw [← part hx inX]
    exact erase_subset ..
  rw [← part hw hz]
  exact del hw hx hz inX

/-- A family of distinct one-point extensions can be injected into
any set that meets every extension outside the fixed core. -/
theorem labels (size : ∀ X ∈ G, X.card = 5) (core : ∀ X ∈ G, I ⊆ X)
    (hi : I.card = 4) (hits : ∀ X ∈ G, ∃ x ∈ T, x ∈ X ∧ x ∉ I) :
    G.card ≤ T.card := by
  have sub : G ⊆ T.image (fun x => insert x I) := by
    intro X hx
    obtain ⟨p,hp,hpx,hpi⟩ := hits X hx
    exact mem_image.mpr ⟨p,hp,eq_of_subset_of_card_le (insert_subset hpx (core X hx))
      (by rw [card_insert_of_notMem hpi,hi,size X hx])⟩
  exact (card_le_card sub).trans card_image_le

theorem board_labels (inside : Inside n G) (size : ∀ X ∈ G, X.card = 5)
    (core : ∀ X ∈ G, I ⊆ X) (hi : I.card = 4) (sub : I ⊆ board n) :
    G.card ≤ n - 4 := by
  have bound : G.card ≤ (board n \ I).card := by
    apply labels size core hi
    intro X hx
    have pos : 0 < (X \ I).card := by
      have := card_sdiff_add_card_eq_card (core X hx)
      have := size X hx
      omega
    obtain ⟨v,hv⟩ := card_pos.mp pos
    obtain ⟨a₁,a₂⟩ := mem_sdiff.mp hv
    exact ⟨v,mem_sdiff.mpr ⟨inside hx a₁,a₂⟩,a₁,a₂⟩
  have := card_sdiff_add_card_eq_card sub
  rw [card_board] at this
  omega

/-- A point of the common core distinct from c has a six-avoider.
This applies at both heights, with no requirement that h = 6. -/
theorem avoids_core (r : Second F c u Y) (k : Y.card = 6)
    (core : ∀ X ∈ shorts F, I ⊆ X) (hx : x ∈ I) (hc : x ≠ c) :
    ∃ V ∈ level F 6, x ∉ V ∧ (I ∩ V).card < I.card := by
  obtain ⟨V,hv,hxv,le⟩ := r.rest x hc
  have six : V.card = 6 := by
    have lb : ¬ V.card < 6 := fun lt => hxv (core V (mem_shorts.mpr ⟨hv,lt⟩) hx)
    omega
  refine ⟨V,mem_level.mpr ⟨hv,six⟩,hxv,?_⟩
  by_contra! ge
  have eq : I ∩ V = I := eq_of_subset_of_card_le inter_subset_left ge
  exact hxv ((mem_inter.mp (show x ∈ I ∩ V by rw [eq]; exact hx)).2)

/-- At indices 41, 43, 51 the deletion excludes an additional point,
since a proper intersection must itself be a progression. -/
theorem reduced_partner (w : Witness F n c B) (r : Second F c u Y) (k : Y.card = 6)
    (hs : S ∈ shorts F) (sz : S.card = 4 ∨ S.card = 5)
    (core : ∀ X ∈ shorts F, S ⊆ X) :
    ∃ T ∈ F, S ≠ T ∧ T.card = 6 ∧ (S ∩ T).card + 2 ≤ S.card := by
  obtain ⟨sf,lt⟩ := mem_shorts.mp hs
  have hc := (short_points w r sf (by omega)).1
  have bad : ∃ x ∈ S, x ≠ c ∧ ¬ AP (S.erase x) := by
    rcases sz with h|h
    · exact erase_four h hc
    · exact erase_five h c
  obtain ⟨p,hp,hpc,hbad⟩ := bad
  obtain ⟨T,ht,hpt,_⟩ := avoids_core r k core hp hpc
  obtain ⟨tf,six⟩ := mem_level.mp ht
  have ne : S ≠ T := fun e => hpt (e ▸ hp)
  refine ⟨T,tf,ne,six,?_⟩
  have sub : S ∩ T ⊆ S.erase p := by
    intro v hv
    obtain ⟨a₁,a₂⟩ := mem_inter.mp hv
    exact mem_erase.mpr ⟨fun e => hpt (e ▸ a₂),a₁⟩
  by_contra! small
  have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem hp]; omega)
  exact hbad (eq ▸ w.good sf tf ne)

/-- Large five-set cores force a nonempty split even at height six.
If the avoider missed the core entirely, seven distinct exterior points
would have to fit inside it. -/
theorem large_hit (w : Witness F n c B) (r : Second F c u Y) (k : Y.card = 6)
    (size : ∀ X ∈ shorts F, X.card = 5) (core : ∀ X ∈ shorts F, I ⊆ X)
    (hi : I.card = 4) (big : 6 < (shorts F).card) : SplitByLevel F 6 I := by
  obtain ⟨x,hx,hxc⟩ := exists_mem_ne (show 2 ≤ I.card by omega) c
  obtain ⟨T,ht,_,lt⟩ := avoids_core r k core hx hxc
  obtain ⟨tf,six⟩ := mem_level.mp ht
  refine ⟨T,ht,?_,lt⟩
  by_contra miss
  have bound : (shorts F).card ≤ T.card := by
    apply labels size core hi
    intro X hx'
    have xf := (mem_shorts.mp hx').1
    obtain ⟨v,hv,hv'⟩ := w.good.hits tf xf (w.good.ne w.many tf)
    exact ⟨v,hv,hv',fun hin => miss (card_pos.mpr ⟨v,mem_inter.mpr ⟨hin,hv⟩⟩)⟩
  omega

/-- Every minimum below six selects one of the nine short modes. -/
theorem short_selection (w : Witness F n c B) (r : Second F c u Y) (k : Y.card = 6)
    (short : ∃ E ∈ F, E.card < 6) : ∃ i, Active n F i := by
  obtain ⟨E,he,small⟩ := short
  obtain ⟨S,hs,least⟩ := exists_min_image F card ⟨E,he⟩
  have lt : S.card < 6 := lt_of_le_of_lt (least E he) small
  have sf : S ∈ shorts F := mem_shorts.mpr ⟨hs,lt⟩
  have sub : shorts F ⊆ F := filter_subset ..
  have meet {X W : Block} (hx : X ∈ shorts F) (hw : W ∈ shorts F) :
      2 ≤ (X ∩ W).card := by
    apply short_overlap w r (sub hx) _ (sub hw)
    · rw [k]
      exact (mem_shorts.mp hw).2
    · rw [k]
      exact (mem_shorts.mp hx).2
  have s2 := (meet sf sf).trans (card_le_card inter_subset_left)
  by_cases low : S.card ≤ 3
  · obtain ⟨hy,hyu⟩ := mem_avoids.mp r.misses
    have hu := (short_points w r hs (by omega)).2
    have ne : S ≠ Y := fun e => hyu (e ▸ hu)
    have j := card_pos.mpr (w.good hs hy ne).ne
    have j' : (S ∩ Y).card < S.card := by
      by_contra! ge
      have eq : S ∩ Y = S := eq_of_subset_of_card_le inter_subset_left ge
      exact hyu (mem_inter.mp (show u ∈ S ∩ Y by rw [eq]; exact hu)).2
    by_cases two : S.card = 2
    · exact ⟨20,S,hs,Y,hy,ne,least,0,.two two k (by omega),Or.inl rfl⟩
    · exact ⟨30,S,hs,Y,hy,ne,least,0,.three (by omega) k (by omega),Or.inl rfl⟩
  have s45 : S.card = 4 ∨ S.card = 5 := by omega
  by_cases few : (shorts F).card ≤ 1
  · have one : (shorts F).card = 1 := by
      have := card_pos.mpr (show (shorts F).Nonempty from ⟨S,sf⟩)
      omega
    have core : ∀ X ∈ shorts F, S ⊆ X := by
      intro X hx
      have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr sf) (by simp [one])
      have e : X = S := mem_singleton.mp (eq.symm ▸ hx : X ∈ ({S} : Family))
      exact e.symm ▸ Subset.rfl
    obtain ⟨T,ht,ne,six,smallj⟩ := reduced_partner w r k sf s45 core
    rcases s45 with h | h
    · exact ⟨41,S,hs,T,ht,ne,least,0,.four h six (by omega) one,Or.inl rfl⟩
    · exact ⟨51,S,hs,T,ht,ne,least,0,.five h six (by omega) one,Or.inl rfl⟩
  obtain ⟨T,ht,ne⟩ := exists_mem_ne (show 2 ≤ (shorts F).card by omega) S
  rcases s45 with h4 | h5
  · by_cases core : ∀ X ∈ shorts F, S ⊆ X
    · have ap := w.good hs (sub ht) ne.symm
      rw [inter_eq_left.mpr (core T ht)] at ap
      have size : ∀ X ∈ (shorts F).erase S, X.card = 5 := by
        intro X hx
        obtain ⟨ne',hx'⟩ := mem_erase.mp hx
        have notle : ¬ X.card ≤ S.card :=
          fun le => ne' (eq_of_subset_of_card_le (core X hx') le).symm
        have := (mem_shorts.mp hx').2
        omega
      have bound := board_labels (w.inside.sub ((erase_subset S (shorts F)).trans sub)) size
        (fun X hx => core X (mem_erase.mp hx).2) h4 (w.inside hs)
      have n4 := card_le_card (w.inside hs)
      rw [card_board] at n4
      have := card_erase_add_one sf
      obtain ⟨V,hv,nev,six,smallj⟩ := reduced_partner w r k sf (.inl h4) core
      exact ⟨43,S,hs,V,hv,nev,least,0,
        .coreFour h4 six (by omega) ap core (by omega) (by omega),Or.inl rfl⟩
    push Not at core
    obtain ⟨V,hv,hn⟩ := core
    have smallj : (S ∩ V).card < S.card := by
      by_contra! ge
      have eq : S ∩ V = S := eq_of_subset_of_card_le inter_subset_left ge
      apply hn
      rw [← eq]
      exact inter_subset_right
    have nev : S ≠ V := fun e => hn (e ▸ Subset.rfl)
    have lo := least V (sub hv)
    have hi := (mem_shorts.mp hv).2
    exact ⟨42,S,hs,V,sub hv,nev,least,0,
      .otherFour h4 (by omega) (meet sf hv) (by omega),Or.inl rfl⟩
  have size : ∀ X ∈ shorts F, X.card = 5 := by
    intro X hx
    have := least X (sub hx)
    have := (mem_shorts.mp hx).2
    omega
  by_cases pair : ∃ X ∈ shorts F, ∃ V ∈ shorts F, X ≠ V ∧ (X ∩ V).card ≤ 3
  · obtain ⟨X,hx,V,hv,neq,hi⟩ := pair
    have floor : NoShort F X.card := by
      rw [size X hx,← h5]
      exact least
    exact ⟨52,X,sub hx,V,sub hv,neq,floor,0,
      .otherFive (size X hx) (size V hv) (meet hx hv) hi,Or.inl rfl⟩
  have all4 : ∀ X ∈ shorts F, ∀ V ∈ shorts F, X ≠ V → (X ∩ V).card = 4 := by
    intro X hx V hv neq
    have up := (level_overlap w.good
      (mem_level.mpr ⟨sub hx,size X hx⟩) (mem_level.mpr ⟨sub hv,size V hv⟩) neq).2
    have low4 : ¬ (X ∩ V).card ≤ 3 := fun le => pair ⟨X,hx,V,hv,neq,le⟩
    omega
  have j := all4 S sf T ht ne.symm
  by_cases small6 : (shorts F).card ≤ 6
  · exact ⟨53,S,hs,T,sub ht,ne.symm,least,0,
      .fewFive h5 (size T ht) j small6,Or.inl rfl⟩
  have big := lt_of_not_ge small6
  have core := common_four size all4 big sf ht ne.symm
  have bound := board_labels (w.inside.sub sub) size core j (inter_subset_left.trans (w.inside hs))
  obtain ⟨V,hv,pos,below⟩ := large_hit w r k size core j big
  exact ⟨54,S,hs,T,sub ht,ne.symm,least,((S ∩ T) ∩ V).card,
    .coreFive h5 (size T ht) j core big bound pos (below.trans_eq j),
    Or.inr ⟨pos,below,V,hv,rfl⟩⟩

/-- Exact seam with the compressed-incidence alternative. In particular
a five-term split alone does not trigger any of 62, 63 or 64. -/
theorem coverage (w : Witness F n c B) (r : Second F c u Y) (k : Y.card = 6) :
    (NoShort F 6 ∧ Unsplit F 6) ∨ ∃ i, Active n F i := by
  by_cases early : ∃ X ∈ F, X.card < 6
  · exact Or.inr (short_selection w r k early)
  have floor : NoShort F 6 :=
    fun X hx => le_of_not_gt (fun lt => early ⟨X,hx,lt⟩)
  by_cases proper : ∃ X ∈ level F 6, ∃ V ∈ level F 6, X ≠ V ∧
      2 ≤ (X ∩ V).card ∧ (X ∩ V).card ≤ 4 ∧ SplitByLevel F 6 (X ∩ V)
  · obtain ⟨X,hx,V,hv,ne,lo,hi,W,hw,pos,below⟩ := proper
    obtain ⟨xf,x6⟩ := mem_level.mp hx
    obtain ⟨vf,v6⟩ := mem_level.mp hv
    exact Or.inr ⟨60+(X ∩ V).card,X,xf,V,vf,ne,by rw [x6]; exact floor,((X ∩ V) ∩ W).card,
      .split x6 v6 lo hi pos below,Or.inr ⟨pos,below,W,hw,rfl⟩⟩
  exact Or.inl ⟨floor,fun X hx V hv ne lo hi sp => proper ⟨X,hx,V,hv,ne,lo,hi,sp⟩⟩

theorem active_iff (w : Witness F n c B) (r : Second F c u Y) (k : Y.card = 6) :
    (∃ i, Active n F i) ↔ ¬ (NoShort F 6 ∧ Unsplit F 6) := by
  constructor
  · rintro ⟨_,S,hs,T,ht,ne,_,b,row,hit⟩ ⟨floor,inc⟩
    have min6 := floor S hs
    have data : S.card = 6 ∧ T.card = 6 ∧ 2 ≤ (S ∩ T).card ∧
        (S ∩ T).card ≤ 4 ∧ 0 < b := by
      cases row <;> omega
    obtain ⟨s,t,lo,hi,pos⟩ := data
    obtain ⟨_,lt,W,hw,eq⟩ := hit.resolve_left (by omega)
    exact inc S (mem_level.mpr ⟨hs,s⟩) T (mem_level.mpr ⟨ht,t⟩)
      ne lo hi ⟨W,hw,eq.symm ▸ pos,by rw [eq]; exact lt⟩
  · exact (coverage w r k).resolve_left

/-- The index can be projected to the retained ranges of cut6. -/
theorem Row.indices (row : Row n F S T i a) :
    (S.card = 2 ∧ i = 20) ∨ (S.card = 3 ∧ i = 30) ∨
    (S.card = 4 ∧ 41 ≤ i ∧ i ≤ 43) ∨ (S.card = 5 ∧ 51 ≤ i ∧ i ≤ 54) ∨
    (S.card = 6 ∧ 62 ≤ i ∧ i ≤ 64) := by
  cases row <;> omega

/-- Whenever h > 6, c belongs to the first charged part, even in D'.
The lower bound on the overlap at h = 6 follows from Good. -/
theorem initial_part (w : Witness F n c B) (hs : S ∈ F) (ht : T ∈ F)
    (ne : S ≠ T) (row : Row n F S T i a) (hit : Hit F (S ∩ T) a) :
    AP (S ∩ T) ∧ 1 ≤ (S ∩ T).card ∧
      (6 < B.card → c ∈ S ∩ T ∧
        (a = 0 ∨ ∃ W ∈ level F 6, c ∈ (S ∩ T) ∩ W ∧ ((S ∩ T) ∩ W).card = a)) := by
  have ap := w.good hs ht ne
  refine ⟨ap,card_pos.mpr ap.ne,?_⟩
  intro gap
  have caps : S.card ≤ 6 ∧ T.card ≤ 6 := by cases row <;> omega
  have root : c ∈ S ∩ T := mem_inter.mpr
    ⟨level_through w (lt_of_le_of_lt caps.1 gap) (mem_level.mpr ⟨hs,rfl⟩),
     level_through w (lt_of_le_of_lt caps.2 gap) (mem_level.mpr ⟨ht,rfl⟩)⟩
  refine ⟨root,?_⟩
  rcases hit with zero | ⟨_,_,W,hw,e⟩
  · exact Or.inl zero
  · exact Or.inr ⟨W,hw,mem_inter.mpr ⟨root,level_through w gap hw⟩,e⟩

/-- These four numerical inputs are exactly the general short bounds from
middle.tex. No further assumption on the common-core counts is required. -/
structure ShortBounds (n : ℕ) (F : Family) : Prop where
  two : NoShort F 2 → (shorts F).card ≤ n + 7
  three : NoShort F 3 → (shorts F).card ≤ n + 6
  four : NoShort F 4 → (shorts F).card ≤ n + 3
  five : NoShort F 5 → (shorts F).card ≤ n - 2

def reserve (n i : ℕ) : ℕ :=
  if i = 20 then n+7 else if i = 30 then n+6 else
  if i = 41 then 1 else if i = 42 then n+3 else if i = 43 then n-3 else
  if i = 51 then 1 else if i = 52 then n-2 else if i = 53 then 6 else
  if i = 54 then n-4 else 0

theorem Active.reserve_le (h : Active n F i) (prices : ShortBounds n F) :
    (shorts F).card ≤ reserve n i := by
  obtain ⟨S,_,T,_,_,floor,b,row,_⟩ := h
  cases row with
  | two size _ _ => rw [size] at floor; exact prices.two floor
  | three size _ _ => rw [size] at floor; exact prices.three floor
  | four _ _ _ one => exact one.le
  | otherFour size _ _ _ => rw [size] at floor; exact prices.four floor
  | coreFour _ _ _ _ _ _ bound => exact bound
  | five _ _ _ one => exact one.le
  | otherFive size _ _ _ => rw [size] at floor; exact prices.five floor
  | fewFive _ _ _ bound => exact bound
  | coreFive _ _ _ _ _ bound _ _ => exact bound
  | split size _ _ _ _ _ =>
    rw [size] at floor
    have no : shorts F = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro X hx
      obtain ⟨xf,lt⟩ := mem_shorts.mp hx
      exact lt.not_ge (floor X xf))
    rw [no,card_empty]
    exact Nat.zero_le _

end Conjectures.Erdos272.Middle.PierModes
