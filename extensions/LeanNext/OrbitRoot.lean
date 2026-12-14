module

public import Lean272.CertificateLeaf
public import Conjectures.Erdos272.Mirror

/-!
Proposition 4.1 (prop:twentyone), §4.1 "Branching and covers" and
§4.2 "The exceptional orbit" in twentyone.tex. The board here is one-based.
Reflection acts on the whole clique. The first occupied orbit contributes
only its chosen representative to the fixed part of the clique.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.OrbitRoot
open Finset
open CertificateLeaf (edge)

variable {n b k : ℕ} {F G : Family} {X Y : Block} {xs pre : List Block}

/-- Only previously processed orbits are deleted in full. -/
def removed (n : ℕ) (pre : List Block) : List Block :=
  pre ++ pre.map (reflected n)

def rest (n : ℕ) (pre : List Block) : Family :=
  CliqueBranch.residual (board n).powerset (removed n pre)

def branch (n : ℕ) (pre : List Block) (X : Block) : Family :=
  CliqueBranch.child edge (board n).powerset (removed n pre) X

theorem mem_removed :
    Y ∈ removed n pre ↔ Y ∈ pre ∨ reflected n Y ∈ pre := by
  rw [removed, List.mem_append]
  constructor
  · rintro (h | h)
    · exact .inl h
    obtain ⟨Z, hz, rfl⟩ := List.mem_map.mp h
    exact .inr (by rwa [reflected_reflected])
  rintro (h | h)
  · exact .inl h
  exact .inr (List.mem_map.mpr ⟨reflected n Y, h, reflected_reflected n Y⟩)

theorem mem_rest :
    Y ∈ rest n pre ↔ Y ⊆ board n ∧ Y ∉ pre ∧ reflected n Y ∉ pre := by
  rw [rest, CliqueBranch.mem_residual, mem_powerset, mem_removed, not_or]

theorem reverse_rest (hy : Y ∈ rest n pre) : reflected n Y ∈ rest n pre := by
  obtain ⟨sub, h, hr⟩ := mem_rest.mp hy
  refine mem_rest.mpr ⟨?_, hr, by rwa [reflected_reflected]⟩
  intro x hx
  exact mirror_board.mp (sub (mem_reflected.mp hx))

theorem mem_branch :
    Y ∈ branch n pre X ↔ Y ∈ rest n pre ∧ Y ≠ X ∧ AP (X ∩ Y) := by
  rw [branch, CliqueBranch.mem_child, rest, CliqueBranch.mem_residual,
    CertificateLeaf.edge_eq]
  exact and_assoc.symm

/-- The mate of an active root is retained precisely when it is a distinct
neighbour. No other member of the orbit is discarded at the current step. -/
theorem reflected_neighbour (hx : X ∈ rest n pre) :
    reflected n X ∈ branch n pre X ↔
      reflected n X ≠ X ∧ AP (X ∩ reflected n X) := by
  rw [mem_branch]
  exact ⟨fun h => h.2, fun h => ⟨reverse_rest hx, h⟩⟩

/-- A clique with its first occupied orbit oriented to contain X. -/
structure Hit (n : ℕ) (pre : List Block) (X : Block) (G : Family) : Prop where
  root : X ∈ G
  earlier : G ⊆ rest n pre
  good : Good G

theorem Hit.inside (h : Hit n pre X G) : Inside n G :=
  fun _ hy => (mem_rest.mp (h.earlier hy)).1

theorem Hit.remaining (h : Hit n pre X G) :
    G.erase X ⊆ branch n pre X ∧ Good (G.erase X) := by
  refine ⟨?_, h.good.sub (erase_subset _ _)⟩
  intro Y hy
  obtain ⟨ne, hg⟩ := mem_erase.mp hy
  exact mem_branch.mpr ⟨h.earlier hg, ne, h.good h.root hg ne.symm⟩

/-- Applied to a union of a family and its reflection, the ordinary first-hit
lemma selects an orbit. It does not replace the clique by that union. -/
theorem descend (xs : List Block) (hi : Inside n F) (hg : Good F) :
    F ⊆ rest n xs ∨
    ∃ (pre : List Block) (X : Block) (post : List Block) (G : Family),
      xs = pre ++ X :: post ∧ (G = F ∨ G = reflect n F) ∧ Hit n pre X G := by
  have keep (ys : List Block) (miss : ∀ Z ∈ ys, Z ∉ F ∪ reflect n F) :
      F ⊆ rest n ys := by
    intro Y hy
    refine mem_rest.mpr ⟨hi hy, fun h => miss Y h (mem_union.mpr (.inl hy)), ?_⟩
    intro hm
    exact miss (reflected n Y) hm
      (mem_union.mpr (.inr (mem_reflect.mpr (by rwa [reflected_reflected]))))
  rcases CliqueBranch.firstOrNone (F ∪ reflect n F) xs with miss | ⟨ys, X, zs, eq, hx, hm⟩
  · exact .inl (keep xs miss)
  right
  have sub := keep ys hm
  rcases mem_union.mp hx with h | h
  · exact ⟨ys, X, zs, F, eq, .inl rfl, h, sub, hg⟩
  refine ⟨ys, X, zs, reflect n F, eq, .inr rfl, h, ?_, hg.reverse n⟩
  intro Y hy
  have hr := reverse_rest (sub (mem_reflect.mp hy))
  rwa [reflected_reflected] at hr

theorem Hit.bound (h : Hit n pre X G)
    (upper : CliqueBranch.Upper edge (branch n pre X) b) : G.card ≤ b + 1 := by
  obtain ⟨sub, good⟩ := h.remaining
  rw [CertificateLeaf.edge_eq] at upper
  have he := upper sub good
  rw [card_erase_of_mem h.root] at he
  omega

/-- One obligation per feasible representative and one for the final residual.
An exceptional representative may use a different argument on its fixed clique. -/
theorem split_bound (xs : List Block) (hi : Inside n F) (hg : Good F)
    (last : CliqueBranch.Upper edge (rest n xs) b)
    (roots : ∀ (ys : List Block) (Z : Block) (zs : List Block) (K : Family),
      xs = ys ++ Z :: zs → Hit n ys Z K → K.card ≤ b) : F.card ≤ b := by
  rcases descend xs hi hg with sub | ⟨ys, Z, zs, K, eq, which, hit⟩
  · rw [CertificateLeaf.edge_eq] at last
    exact last sub hg
  have h := roots ys Z zs K eq hit
  rcases which with rfl | rfl
  · exact h
  rwa [reflect_card] at h

/-- The ordinary root tests are also necessary. Any admissible subfamily
of the child extends by adjoining the chosen representative. -/
theorem insert_root (hx : X ∈ rest n pre) (sub : G ⊆ branch n pre X) (hg : Good G) :
    Hit n pre X (insert X G) ∧ (insert X G).card = G.card + 1 := by
  have ne : X ∉ G := fun h => (mem_branch.mp (sub h)).2.1 rfl
  refine ⟨⟨mem_insert_self _ _, ?_, ?_⟩, card_insert_of_notMem ne⟩
  · intro Y hy
    rcases mem_insert.mp hy with rfl | ht
    · exact hx
    exact (mem_branch.mp (sub ht)).1
  intro S hs T ht hne
  rcases mem_insert.mp hs with rfl | hsG
  · have ht' := (mem_insert.mp ht).resolve_left hne.symm
    exact (mem_branch.mp (sub ht')).2.2
  rcases mem_insert.mp ht with rfl | htG
  · rw [inter_comm]
    exact (mem_branch.mp (sub hsG)).2.2
  exact hg hsG htG hne

/-- Exact decomposition for any list, even with repeated or incomplete orbits.
The final residual keeps the original target. -/
theorem upper_iff :
    CliqueBranch.Upper edge (board n).powerset (b + 1) ↔
      CliqueBranch.Upper edge (rest n xs) (b + 1) ∧
      ∀ (ys : List Block) (Z : Block) (zs : List Block),
        xs = ys ++ Z :: zs → Z ∈ rest n ys →
          CliqueBranch.Upper edge (branch n ys Z) b := by
  constructor
  · intro upper
    constructor
    · intro K sub clique
      exact upper (fun _ hy => mem_powerset.mpr (mem_rest.mp (sub hy)).1) clique
    intro ys Z zs _ hz K sub clique
    rw [CertificateLeaf.edge_eq] at clique upper
    obtain ⟨hit, card⟩ := insert_root hz sub clique
    have bound := upper (fun _ hy => mem_powerset.mpr (hit.inside hy)) hit.good
    rw [card] at bound
    omega
  rintro ⟨last, roots⟩ K sub clique
  rw [CertificateLeaf.edge_eq] at clique
  exact split_bound xs (F := K) (fun _ h => mem_powerset.mp (sub h)) clique last
    (fun ys Z zs _ eq hit => hit.bound (roots ys Z zs eq (hit.earlier hit.root)))

/-- Coverage alone gives the minimum size in the residual.
It suffices that each small mask or its reflection appeared somewhere. -/
def Covers (n k : ℕ) (xs : List Block) : Prop :=
  ∀ Y ⊆ board n, Y.card < k → Y ∈ removed n xs

def large (n k : ℕ) : Family :=
  (board n).powerset.filter fun Y => k ≤ Y.card

theorem Covers.remaining (hc : Covers n k xs) : rest n xs ⊆ large n k := by
  intro Y hy
  obtain ⟨sub, absent⟩ := CliqueBranch.mem_residual.mp hy
  exact mem_filter.mpr ⟨sub, le_of_not_gt (fun lt => absent (hc Y (mem_powerset.mp sub) lt))⟩

/-- If all listed masks are small as well, the final candidate set is exact. -/
theorem rest_eq (hc : Covers n k xs) (small : ∀ Z ∈ xs, Z.card < k) :
    rest n xs = large n k := by
  apply Subset.antisymm hc.remaining
  intro Y hy
  obtain ⟨sub, size⟩ := mem_filter.mp hy
  refine mem_rest.mpr ⟨mem_powerset.mp sub, fun h => size.not_gt (small Y h), ?_⟩
  intro h
  have ht := small (reflected n Y) h
  rw [reflected_card] at ht
  exact size.not_gt ht

private theorem take_first {m : ℕ} {ys zs : List Block}
    (le : m ≤ ys.length) (hy : Y ∈ (ys ++ zs).take m) : Y ∈ ys := by
  induction ys generalizing m with
  | nil =>
    have he : m = 0 := Nat.eq_zero_of_le_zero le
    simp [he] at hy
  | cons Z ys ih =>
    cases m with
    | zero => simp at hy
    | succ m =>
      have hm : m ≤ ys.length := Nat.le_of_succ_le_succ le
      have hmemb : Y ∈ Z :: (ys ++ zs).take m := hy
      rcases List.mem_cons.mp hmemb with eq | h
      · exact List.mem_cons.mpr (.inl eq)
      exact List.mem_cons.mpr (.inr (ih hm h))

/-- An initial list certified to exhaust smaller sizes remains exhausted
at every later root, including the representative itself. -/
theorem Hit.minimum {m : ℕ} {post : List Block}
    (hit : Hit n pre X G) (eq : xs = pre ++ X :: post)
    (cov : Covers n k (xs.take m)) (le : m ≤ pre.length) :
    ∀ Y ∈ G, k ≤ Y.card := by
  intro Y hy
  obtain ⟨sub, miss, flip⟩ := mem_rest.mp (hit.earlier hy)
  apply le_of_not_gt
  intro lt
  have hm := mem_removed.mp (cov Y sub lt)
  rw [eq] at hm
  rcases hm with h | h
  · exact miss (take_first le h)
  exact flip (take_first le h)

/-- All-ordinary version. Each checked child is evaluated on the computed
candidate set for its own prefix, with no neighbourhood supplied as input. -/
theorem of_checks (xs : List Block) (tail : CertificateLeaf.Node)
    (ht : CertificateLeaf.check tail (rest n xs) (b + 1) = true)
    (roots : ∀ (ys : List Block) (Z : Block) (zs : List Block),
      xs = ys ++ Z :: zs → Z ∈ rest n ys →
      ∃ t, CertificateLeaf.check t (branch n ys Z) b = true) :
    CliqueBranch.Upper edge (board n).powerset (b + 1) := by
  refine (upper_iff (xs := xs)).mpr ⟨CertificateLeaf.sound tail ht, ?_⟩
  intro ys Z zs eq hz
  obtain ⟨t, h⟩ := roots ys Z zs eq hz
  exact CertificateLeaf.sound t h

/-- On the one-based board, the exceptional zero-based mask {0,10,17}
is {1,11,18}. -/
def special : Block := {1, 11, 18}

/-- Proposition 4.1 reduced to the ordinary node checks and the exceptional
family argument in §4.2. Use the concatenated short and four-point lists.
Index 166 counts prior representatives, not the masks they remove.
No acceptance or coverage of external certificate data is asserted here. -/
theorem twentyOne (xs : List Block)
    (early : Covers 21 3 (xs.take 122)) (allSmall : Covers 21 5 xs)
    (fixed : ∀ (ys : List Block) (Z : Block) (zs : List Block),
      xs = ys ++ Z :: zs → ys.length = 166 → Z = special)
    (ordinary : ∀ (ys : List Block) (Z : Block) (zs : List Block),
      xs = ys ++ Z :: zs → ys.length ≠ 166 → Z ∈ rest 21 ys →
      ∃ t, CertificateLeaf.check t (branch 21 ys Z) 215 = true)
    (tail : CertificateLeaf.Node)
    (ht : CertificateLeaf.check tail (large 21 5) 216 = true)
    (exceptional : ∀ K : Family, Inside 21 K → Good K →
      special ∈ K → (∀ Y ∈ K, 3 ≤ Y.card) → K.card ≤ 216)
    (hi : Inside 21 F) (hg : Good F) : F.card ≤ 216 := by
  refine split_bound xs hi hg ?_ ?_
  · intro K sub clique
    exact CertificateLeaf.sound tail ht (sub.trans allSmall.remaining) clique
  intro ys Z zs K eq hit
  by_cases idx : ys.length = 166
  · have root := hit.root
    rw [fixed ys Z zs eq idx] at root
    exact exceptional K hit.inside hit.good root (hit.minimum eq early (by omega))
  obtain ⟨t, ok⟩ := ordinary ys Z zs eq idx (hit.earlier hit.root)
  exact hit.bound (CertificateLeaf.sound t ok)

end Conjectures.Erdos272.Middle.OrbitRoot
