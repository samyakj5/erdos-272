module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.GulfLightTableL0d0n300k13h13
public import Conjectures.Erdos272.GulfLightTableL0d0n301k13h13
public import Conjectures.Erdos272.GulfLightTableL1d1n300k13h13
public import Conjectures.Erdos272.GulfLightTableL1d1n301k13h13
public import Conjectures.Erdos272.GulfLightTableL0d0n302k13h13
public import Conjectures.Erdos272.GulfLightTableL0d0n303k13h13
public import Conjectures.Erdos272.GulfLightTableL1d1n302k13h13
public import Conjectures.Erdos272.GulfLightTableL2d2n300k13h13
public import Conjectures.Erdos272.GulfLightTableL0d0n304k13h13
public import Conjectures.Erdos272.GulfLightTableL0d0n305k13h13
public import Conjectures.Erdos272.GulfLightTableL1d1n304k13h13
public import Conjectures.Erdos272.GulfLightTableL0d0n306k13h13
public import Conjectures.Erdos272.GulfLightTableL0d0n307k13h13
public import Conjectures.Erdos272.GulfLightTableL1d1n306k13h13
public import Conjectures.Erdos272.GulfLightTableL2d2n304k13h13
public import Conjectures.Erdos272.GulfLightTableL4d3n300k13h13
public import Conjectures.Erdos272.GulfLightTableL4d3n304k13h13
public import Conjectures.Erdos272.GulfLightTableL0d0n308k13h13
public import Conjectures.Erdos272.GulfLightTableL1d1n308k13h13
public import Conjectures.Erdos272.GulfLightTableL1d0n310k13h13
public import Conjectures.Erdos272.GulfLightTableL2d2n308k13h13
public import Conjectures.Erdos272.GulfLightTableL1d0n312k13h13
public import Conjectures.Erdos272.GulfLightTableL1d0n314k13h13
public import Conjectures.Erdos272.GulfLightTableL2d2n312k13h13
public import Conjectures.Erdos272.GulfLightTableL4d3n308k13h13
public import Conjectures.Erdos272.GulfLightTableL8d5n300k13h13
public import Conjectures.Erdos272.GulfLightTableL8d5n308k13h13
public import Conjectures.Erdos272.GulfLightTableL16d9n300k13h13
public import Conjectures.Erdos272.GulfLightTableL32d17n300k13h13

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.GulfLightRange

theorem lowerL13 : Section 32 0 300 315 13 13 :=
  (joinH (d:=16) (joinH (d:=8) (joinH (d:=4) (joinN (d:=307) (joinH (d:=2) (joinN (d:=303) (joinH (d:=1) (joinN (d:=301) (joinH (d:=0) (joinN (d:=300) rangeL0d0n300k13h13 rangeL0d0n301k13h13) (joinN (d:=300) rangeL1d1n300k13h13 rangeL1d1n301k13h13)) (joinH (d:=0) (joinN (d:=302) rangeL0d0n302k13h13 rangeL0d0n303k13h13) rangeL1d1n302k13h13)) rangeL2d2n300k13h13) (joinH (d:=1) (joinN (d:=305) (joinH (d:=0) (joinN (d:=304) rangeL0d0n304k13h13 rangeL0d0n305k13h13) rangeL1d1n304k13h13) (joinH (d:=0) (joinN (d:=306) rangeL0d0n306k13h13 rangeL0d0n307k13h13) rangeL1d1n306k13h13)) rangeL2d2n304k13h13)) (joinN (d:=303) rangeL4d3n300k13h13 rangeL4d3n304k13h13)) (joinH (d:=2) (joinN (d:=311) (joinH (d:=1) (joinN (d:=309) (joinH (d:=0) rangeL0d0n308k13h13 rangeL1d1n308k13h13) rangeL1d0n310k13h13) rangeL2d2n308k13h13) (joinH (d:=1) (joinN (d:=313) rangeL1d0n312k13h13 rangeL1d0n314k13h13) rangeL2d2n312k13h13)) rangeL4d3n308k13h13)) (joinN (d:=307) rangeL8d5n300k13h13 rangeL8d5n308k13h13)) rangeL16d9n300k13h13) rangeL32d17n300k13h13)

end ShortBound.GulfLightRange
end Conjectures.Erdos272
