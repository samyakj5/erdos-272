module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.GulfLightTableL0d0n300k14h14
public import Conjectures.Erdos272.GulfLightTableL1d1n300k14h14
public import Conjectures.Erdos272.GulfLightTableL0d0n302k14h14
public import Conjectures.Erdos272.GulfLightTableL0d0n303k14h14
public import Conjectures.Erdos272.GulfLightTableL1d1n302k14h14
public import Conjectures.Erdos272.GulfLightTableL3d2n300k14h14
public import Conjectures.Erdos272.GulfLightTableL0d0n304k14h14
public import Conjectures.Erdos272.GulfLightTableL0d0n305k14h14
public import Conjectures.Erdos272.GulfLightTableL1d1n304k14h14
public import Conjectures.Erdos272.GulfLightTableL0d0n306k14h14
public import Conjectures.Erdos272.GulfLightTableL0d0n307k14h14
public import Conjectures.Erdos272.GulfLightTableL1d1n306k14h14
public import Conjectures.Erdos272.GulfLightTableL3d2n304k14h14
public import Conjectures.Erdos272.GulfLightTableL7d4n300k14h14
public import Conjectures.Erdos272.GulfLightTableL0d0n308k14h14
public import Conjectures.Erdos272.GulfLightTableL0d0n309k14h14
public import Conjectures.Erdos272.GulfLightTableL1d1n308k14h14
public import Conjectures.Erdos272.GulfLightTableL0d0n310k14h14
public import Conjectures.Erdos272.GulfLightTableL1d1n310k14h14
public import Conjectures.Erdos272.GulfLightTableL3d2n308k14h14
public import Conjectures.Erdos272.GulfLightTableL0d0n312k14h14
public import Conjectures.Erdos272.GulfLightTableL0d0n313k14h14
public import Conjectures.Erdos272.GulfLightTableL1d1n312k14h14
public import Conjectures.Erdos272.GulfLightTableL1d0n314k14h14
public import Conjectures.Erdos272.GulfLightTableL3d2n312k14h14
public import Conjectures.Erdos272.GulfLightTableL7d4n308k14h14
public import Conjectures.Erdos272.GulfLightTableL14d8n300k14h14
public import Conjectures.Erdos272.GulfLightTableL29d15n300k14h14
public import Conjectures.Erdos272.GulfLightTableL0d0n301k14h14

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.GulfLightRange

theorem lowerL14 : Section 29 0 300 315 14 14 :=
  (joinH (d:=14) (joinH (d:=7) (joinN (d:=307) (joinH (d:=3) (joinN (d:=303) (joinH (d:=1) (joinN (d:=301) (joinH (d:=0) (joinN (d:=300) rangeL0d0n300k14h14 rangeL0d0n301k14h14) rangeL1d1n300k14h14) (joinH (d:=0) (joinN (d:=302) rangeL0d0n302k14h14 rangeL0d0n303k14h14) rangeL1d1n302k14h14)) rangeL3d2n300k14h14) (joinH (d:=1) (joinN (d:=305) (joinH (d:=0) (joinN (d:=304) rangeL0d0n304k14h14 rangeL0d0n305k14h14) rangeL1d1n304k14h14) (joinH (d:=0) (joinN (d:=306) rangeL0d0n306k14h14 rangeL0d0n307k14h14) rangeL1d1n306k14h14)) rangeL3d2n304k14h14)) rangeL7d4n300k14h14) (joinH (d:=3) (joinN (d:=311) (joinH (d:=1) (joinN (d:=309) (joinH (d:=0) (joinN (d:=308) rangeL0d0n308k14h14 rangeL0d0n309k14h14) rangeL1d1n308k14h14) (joinH (d:=0) rangeL0d0n310k14h14 rangeL1d1n310k14h14)) rangeL3d2n308k14h14) (joinH (d:=1) (joinN (d:=313) (joinH (d:=0) (joinN (d:=312) rangeL0d0n312k14h14 rangeL0d0n313k14h14) rangeL1d1n312k14h14) rangeL1d0n314k14h14) rangeL3d2n312k14h14)) rangeL7d4n308k14h14)) rangeL14d8n300k14h14) rangeL29d15n300k14h14)

end ShortBound.GulfLightRange
end Conjectures.Erdos272
