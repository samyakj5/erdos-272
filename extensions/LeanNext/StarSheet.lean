module

public import LeanNext.StarSplit
public import LeanNext.StarIntervalTable

/-!
paper/tex/pairs.tex, (eq:pairs-window) and Proposition pairs-pre.
Connect the certified primitive counts, the hull and prefix comparisons,
and the positive-star subdivision checker.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarSheet
open StarBoxes StarSplit
noncomputable section

variable {N n lo hi : ℕ} {S : Sheet} {H : Hull}
  {T : StarIntervalTable.Table} {rows : ℕ → ℕ}

def source (T : StarIntervalTable.Table) (rows : ℕ → ℕ) : Data :=
  ⟨StarIntervalTable.packedRoot rows,T.within,T.across⟩

theorem safe (table : StarIntervalTable.Ready N T)
    (root : StarIntervalTable.RootReady N rows) :
    StarWidths.Safe N (dataLoss (source T rows)) := by
  constructor
  · intro l r h
    exact le_trans (StarIntervalTable.packedRoot_eq root l r h).le
      (StarIntervalTable.root_lower table l r h)
  · intro α p q β
    exact StarIntervalTable.empty_lower table
  intro α p q β r
  exact StarIntervalTable.visitor_lower table

theorem certified (table : StarIntervalTable.Ready S.top T)
    (root : StarIntervalTable.RootReady S.top rows)
    (roots : Pass (checkRoot (source T rows) H S.top) 1 (S.top+1))
    (clips : Pass (checkClip H S.top) 0 (S.top-1))
    (widths : Pass (checkWidth (source T rows) H S) 0 (S.top-1))
    (mono : Pass (checkMono S) 0 (S.top-1)) : Certified S :=
  StarSplit.certified (safe table root) roots clips widths mono

/-- Single-sheet application. For a multi-sheet book use
StarBoxes.pairCase with the separate certificates for its entries. -/
theorem pairCase (cert : Certified S) (hn : 100 ≤ n) (hu : n ≤ 299)
    (hl : lo ≤ n) (hh : n ≤ hi) (ok : BlockOK (fun _ => S) lo hi 2 (hi-1)) :
    MiddleBridge.PairCase n :=
  StarBoxes.pairCase (book := fun _ => S) (fun _ => cert) hn hu hl hh ok

end
end Conjectures.Erdos272.Middle.StarSheet
