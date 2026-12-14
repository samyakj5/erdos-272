module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.BayLightTableL0d0n316k13h13
public import Conjectures.Erdos272.BayLightTableL1d1n316k13h13
public import Conjectures.Erdos272.BayLightTableL1d0n318k13h13
public import Conjectures.Erdos272.BayLightTableL2d2n316k13h13
public import Conjectures.Erdos272.BayLightTableL1d0n320k13h13
public import Conjectures.Erdos272.BayLightTableL2d2n320k13h13
public import Conjectures.Erdos272.BayLightTableL4d3n316k13h13
public import Conjectures.Erdos272.BayLightTableL1d0n323k13h13
public import Conjectures.Erdos272.BayLightTableL2d2n323k13h13
public import Conjectures.Erdos272.BayLightTableL2d0n327k13h13
public import Conjectures.Erdos272.BayLightTableL4d3n323k13h13
public import Conjectures.Erdos272.BayLightTableL8d5n316k13h13
public import Conjectures.Erdos272.BayLightTableL2d0n330k13h13
public import Conjectures.Erdos272.BayLightTableL4d3n330k13h13
public import Conjectures.Erdos272.BayLightTableL4d0n337k13h13
public import Conjectures.Erdos272.BayLightTableL8d5n330k13h13
public import Conjectures.Erdos272.BayLightTableL16d9n316k13h13
public import Conjectures.Erdos272.BayLightTableL16d9n330k13h13
public import Conjectures.Erdos272.BayLightTableL4d0n343k13h13
public import Conjectures.Erdos272.BayLightTableL8d5n343k13h13
public import Conjectures.Erdos272.BayLightTableL8d0n356k13h13
public import Conjectures.Erdos272.BayLightTableL16d9n343k13h13
public import Conjectures.Erdos272.BayLightTableL32d17n316k13h13

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.BayLightRange

theorem upperL13 : Section 32 0 316 368 13 13 :=
  (joinH (d:=16) (joinN (d:=342) (joinH (d:=8) (joinN (d:=329) (joinH (d:=4) (joinN (d:=322) (joinH (d:=2) (joinN (d:=319) (joinH (d:=1) (joinN (d:=317) (joinH (d:=0) rangeL0d0n316k13h13 rangeL1d1n316k13h13) rangeL1d0n318k13h13) rangeL2d2n316k13h13) (joinH (d:=1) rangeL1d0n320k13h13 rangeL2d2n320k13h13)) rangeL4d3n316k13h13) (joinH (d:=2) (joinN (d:=326) (joinH (d:=1) rangeL1d0n323k13h13 rangeL2d2n323k13h13) rangeL2d0n327k13h13) rangeL4d3n323k13h13)) rangeL8d5n316k13h13) (joinH (d:=4) (joinN (d:=336) (joinH (d:=2) rangeL2d0n330k13h13 rangeL4d3n330k13h13) rangeL4d0n337k13h13) rangeL8d5n330k13h13)) (joinN (d:=329) rangeL16d9n316k13h13 rangeL16d9n330k13h13)) (joinH (d:=8) (joinN (d:=355) (joinH (d:=4) rangeL4d0n343k13h13 rangeL8d5n343k13h13) rangeL8d0n356k13h13) rangeL16d9n343k13h13)) rangeL32d17n316k13h13)

end ShortBound.BayLightRange
end Conjectures.Erdos272
