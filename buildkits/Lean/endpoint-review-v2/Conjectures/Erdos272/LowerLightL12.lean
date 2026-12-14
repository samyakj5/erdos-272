module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.GulfLightTableL0d0n300k12h12
public import Conjectures.Erdos272.GulfLightTableL1d1n300k12h12
public import Conjectures.Erdos272.GulfLightTableL1d0n302k12h12
public import Conjectures.Erdos272.GulfLightTableL2d2n300k12h12
public import Conjectures.Erdos272.GulfLightTableL1d0n304k12h12
public import Conjectures.Erdos272.GulfLightTableL2d2n304k12h12
public import Conjectures.Erdos272.GulfLightTableL4d3n300k12h12
public import Conjectures.Erdos272.GulfLightTableL4d3n304k12h12
public import Conjectures.Erdos272.GulfLightTableL2d0n308k12h12
public import Conjectures.Erdos272.GulfLightTableL2d0n312k12h12
public import Conjectures.Erdos272.GulfLightTableL4d3n308k12h12
public import Conjectures.Erdos272.GulfLightTableL6d5n300k12h12
public import Conjectures.Erdos272.GulfLightTableL8d7n300k12h12
public import Conjectures.Erdos272.GulfLightTableL8d5n304k12h12
public import Conjectures.Erdos272.GulfLightTableL8d5n308k12h12
public import Conjectures.Erdos272.GulfLightTableL8d5n312k12h12
public import Conjectures.Erdos272.GulfLightTableL16d9n300k12h12
public import Conjectures.Erdos272.GulfLightTableL16d9n308k12h12
public import Conjectures.Erdos272.GulfLightTableL33d17n300k12h12

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.GulfLightRange

theorem lowerL12 : Section 33 0 300 315 12 12 :=
  (joinH (d:=16) (joinH (d:=8) (joinH (d:=4) (joinN (d:=307) (joinH (d:=2) (joinN (d:=303) (joinH (d:=1) (joinN (d:=301) (joinH (d:=0) rangeL0d0n300k12h12 rangeL1d1n300k12h12) rangeL1d0n302k12h12) rangeL2d2n300k12h12) (joinH (d:=1) rangeL1d0n304k12h12 rangeL2d2n304k12h12)) (joinN (d:=303) rangeL4d3n300k12h12 rangeL4d3n304k12h12)) (joinH (d:=2) (joinN (d:=311) rangeL2d0n308k12h12 rangeL2d0n312k12h12) rangeL4d3n308k12h12)) (joinN (d:=307) (joinN (d:=303) (joinH (d:=6) rangeL6d5n300k12h12 rangeL8d7n300k12h12) rangeL8d5n304k12h12) (joinN (d:=311) rangeL8d5n308k12h12 rangeL8d5n312k12h12))) (joinN (d:=307) rangeL16d9n300k12h12 rangeL16d9n308k12h12)) rangeL33d17n300k12h12)

end ShortBound.GulfLightRange
end Conjectures.Erdos272
