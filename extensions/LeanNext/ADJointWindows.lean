module

public import LeanNext.ADJointWindowsA
public import LeanNext.ADJointWindowsB
public import LeanNext.ADJointWindowsC
public import LeanNext.ADJointWindowsD
public import LeanNext.ADJointWindowsE

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-window.
Every width and every gap in the positional checker. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointData
open ADCommonData (chart49)

set_option maxHeartbeats 1600000 in
theorem valid : ADJointScan.Valid chart49 amount := by
  refine ⟨increasing,?_⟩
  intro w lo hi z hz
  interval_cases w
  · exact paid6 hz
  · exact paid7 hz
  · exact paid8 hz
  · exact paid9 hz
  · exact paid10 hz
  · exact paid11 hz
  · exact paid12 hz
  · exact paid13 hz
  · exact paid14 hz
  · exact paid15 hz
  · exact paid16 hz
  · exact paid17 hz
  · exact paid18 hz
  · exact paid19 hz
  · exact paid20 hz
  · exact paid21 hz
  · exact paid22 hz
  · exact paid23 hz
  · exact paid24 hz
  · exact paid25 hz
  · exact paid26 hz
  · exact paid27 hz
  · exact paid28 hz
  · exact paid29 hz
  · exact paid30 hz
  · exact paid31 hz
  · exact paid32 hz
  · exact paid33 hz
  · exact paid34 hz
  · exact paid35 hz
  · exact paid36 hz
  · exact paid37 hz
  · exact paid38 hz
  · exact paid39 hz
  · exact paid40 hz
  · exact paid41 hz
  · exact paid42 hz
  · exact paid43 hz
  · exact paid44 hz
  · exact paid45 hz
  · exact paid46 hz

end Conjectures.Erdos272.Middle.ADJointData
