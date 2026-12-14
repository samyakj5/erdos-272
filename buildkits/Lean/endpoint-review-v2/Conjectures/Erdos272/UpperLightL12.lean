module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.BayLightTableL2d0n316k12h12
public import Conjectures.Erdos272.BayLightTableL2d0n320k12h12
public import Conjectures.Erdos272.BayLightTableL4d3n316k12h12
public import Conjectures.Erdos272.BayLightTableL4d0n323k12h12
public import Conjectures.Erdos272.BayLightTableL8d5n316k12h12
public import Conjectures.Erdos272.BayLightTableL8d5n323k12h12
public import Conjectures.Erdos272.BayLightTableL4d0n330k12h12
public import Conjectures.Erdos272.BayLightTableL8d5n330k12h12
public import Conjectures.Erdos272.BayLightTableL12d9n316k12h12
public import Conjectures.Erdos272.BayLightTableL16d13n316k12h12
public import Conjectures.Erdos272.BayLightTableL16d9n330k12h12
public import Conjectures.Erdos272.BayLightTableL8d0n343k12h12
public import Conjectures.Erdos272.BayLightTableL8d0n356k12h12
public import Conjectures.Erdos272.BayLightTableL16d9n343k12h12
public import Conjectures.Erdos272.BayLightTableL33d17n316k12h12
public import Conjectures.Erdos272.BayLightTableL33d17n343k12h12

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.BayLightRange

theorem upperL12 : Section 33 0 316 368 12 12 :=
  (joinH (d:=16) (joinN (d:=342) (joinH (d:=8) (joinN (d:=329) (joinH (d:=4) (joinN (d:=322) (joinH (d:=2) (joinN (d:=319) rangeL2d0n316k12h12 rangeL2d0n320k12h12) rangeL4d3n316k12h12) rangeL4d0n323k12h12) (joinN (d:=322) rangeL8d5n316k12h12 rangeL8d5n323k12h12)) (joinH (d:=4) rangeL4d0n330k12h12 rangeL8d5n330k12h12)) (joinN (d:=329) (joinH (d:=12) rangeL12d9n316k12h12 rangeL16d13n316k12h12) rangeL16d9n330k12h12)) (joinH (d:=8) (joinN (d:=355) rangeL8d0n343k12h12 rangeL8d0n356k12h12) rangeL16d9n343k12h12)) (joinN (d:=342) rangeL33d17n316k12h12 rangeL33d17n343k12h12))

end ShortBound.BayLightRange
end Conjectures.Erdos272
