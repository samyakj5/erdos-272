module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.BayLightTableL0d0n316k14h14
public import Conjectures.Erdos272.BayLightTableL0d0n317k14h14
public import Conjectures.Erdos272.BayLightTableL1d1n316k14h14
public import Conjectures.Erdos272.BayLightTableL1d0n318k14h14
public import Conjectures.Erdos272.BayLightTableL3d2n316k14h14
public import Conjectures.Erdos272.BayLightTableL0d0n320k14h14
public import Conjectures.Erdos272.BayLightTableL1d1n320k14h14
public import Conjectures.Erdos272.BayLightTableL1d0n322k14h14
public import Conjectures.Erdos272.BayLightTableL3d2n320k14h14
public import Conjectures.Erdos272.BayLightTableL1d0n323k14h14
public import Conjectures.Erdos272.BayLightTableL1d0n325k14h14
public import Conjectures.Erdos272.BayLightTableL3d2n323k14h14
public import Conjectures.Erdos272.BayLightTableL3d0n327k14h14
public import Conjectures.Erdos272.BayLightTableL7d4n316k14h14
public import Conjectures.Erdos272.BayLightTableL1d0n330k14h14
public import Conjectures.Erdos272.BayLightTableL3d2n330k14h14
public import Conjectures.Erdos272.BayLightTableL3d0n334k14h14
public import Conjectures.Erdos272.BayLightTableL3d0n337k14h14
public import Conjectures.Erdos272.BayLightTableL7d4n330k14h14
public import Conjectures.Erdos272.BayLightTableL14d8n316k14h14
public import Conjectures.Erdos272.BayLightTableL3d0n343k14h14
public import Conjectures.Erdos272.BayLightTableL3d0n350k14h14
public import Conjectures.Erdos272.BayLightTableL7d4n343k14h14
public import Conjectures.Erdos272.BayLightTableL3d0n356k14h14
public import Conjectures.Erdos272.BayLightTableL7d4n356k14h14
public import Conjectures.Erdos272.BayLightTableL14d8n343k14h14
public import Conjectures.Erdos272.BayLightTableL29d15n316k14h14

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.BayLightRange

theorem upperL14 : Section 29 0 316 368 14 14 :=
  (joinH (d:=14) (joinN (d:=342) (joinH (d:=7) (joinN (d:=329) (joinH (d:=3) (joinN (d:=322) (joinN (d:=319) (joinH (d:=1) (joinN (d:=317) (joinH (d:=0) (joinN (d:=316) rangeL0d0n316k14h14 rangeL0d0n317k14h14) rangeL1d1n316k14h14) rangeL1d0n318k14h14) rangeL3d2n316k14h14) (joinH (d:=1) (joinN (d:=321) (joinH (d:=0) rangeL0d0n320k14h14 rangeL1d1n320k14h14) rangeL1d0n322k14h14) rangeL3d2n320k14h14)) (joinN (d:=326) (joinH (d:=1) (joinN (d:=324) rangeL1d0n323k14h14 rangeL1d0n325k14h14) rangeL3d2n323k14h14) rangeL3d0n327k14h14)) rangeL7d4n316k14h14) (joinH (d:=3) (joinN (d:=336) (joinN (d:=333) (joinH (d:=1) rangeL1d0n330k14h14 rangeL3d2n330k14h14) rangeL3d0n334k14h14) rangeL3d0n337k14h14) rangeL7d4n330k14h14)) rangeL14d8n316k14h14) (joinH (d:=7) (joinN (d:=355) (joinH (d:=3) (joinN (d:=349) rangeL3d0n343k14h14 rangeL3d0n350k14h14) rangeL7d4n343k14h14) (joinH (d:=3) rangeL3d0n356k14h14 rangeL7d4n356k14h14)) rangeL14d8n343k14h14)) rangeL29d15n316k14h14)

end ShortBound.BayLightRange
end Conjectures.Erdos272
