module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.BayLightTableL0d0n300k15h15
public import Conjectures.Erdos272.BayLightTableL0d0n301k15h15
public import Conjectures.Erdos272.BayLightTableL1d1n300k15h15
public import Conjectures.Erdos272.BayLightTableL1d0n302k15h15
public import Conjectures.Erdos272.BayLightTableL0d0n303k15h15
public import Conjectures.Erdos272.BayLightTableL1d1n303k15h15
public import Conjectures.Erdos272.BayLightTableL3d2n300k15h15
public import Conjectures.Erdos272.BayLightTableL1d0n305k15h15
public import Conjectures.Erdos272.BayLightTableL0d0n307k15h15
public import Conjectures.Erdos272.BayLightTableL1d1n307k15h15
public import Conjectures.Erdos272.BayLightTableL3d2n305k15h15
public import Conjectures.Erdos272.BayLightTableL7d4n300k15h15
public import Conjectures.Erdos272.BayLightTableL1d0n309k15h15
public import Conjectures.Erdos272.BayLightTableL1d0n312k15h15
public import Conjectures.Erdos272.BayLightTableL3d2n309k15h15
public import Conjectures.Erdos272.BayLightTableL1d0n314k15h15
public import Conjectures.Erdos272.BayLightTableL3d2n314k15h15
public import Conjectures.Erdos272.BayLightTableL7d4n309k15h15
public import Conjectures.Erdos272.BayLightTableL14d8n300k15h15
public import Conjectures.Erdos272.BayLightTableL3d0n318k15h15
public import Conjectures.Erdos272.BayLightTableL3d0n323k15h15
public import Conjectures.Erdos272.BayLightTableL7d4n318k15h15
public import Conjectures.Erdos272.BayLightTableL3d0n327k15h15
public import Conjectures.Erdos272.BayLightTableL7d4n327k15h15
public import Conjectures.Erdos272.BayLightTableL14d8n318k15h15
public import Conjectures.Erdos272.BayLightTableL28d15n300k15h15
public import Conjectures.Erdos272.BayLightTableL3d0n335k15h15
public import Conjectures.Erdos272.BayLightTableL7d4n335k15h15
public import Conjectures.Erdos272.BayLightTableL3d0n344k15h15
public import Conjectures.Erdos272.BayLightTableL7d4n344k15h15
public import Conjectures.Erdos272.BayLightTableL14d8n335k15h15
public import Conjectures.Erdos272.BayLightTableL3d0n352k15h15
public import Conjectures.Erdos272.BayLightTableL7d4n352k15h15
public import Conjectures.Erdos272.BayLightTableL3d0n361k15h15
public import Conjectures.Erdos272.BayLightTableL7d4n361k15h15
public import Conjectures.Erdos272.BayLightTableL14d8n352k15h15
public import Conjectures.Erdos272.BayLightTableL28d15n335k15h15

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.BayLightRange

theorem upperL15 : Section 28 0 300 368 15 15 :=
  (joinN (d:=334) (joinH (d:=14) (joinN (d:=317) (joinH (d:=7) (joinN (d:=308) (joinH (d:=3) (joinN (d:=304) (joinH (d:=1) (joinN (d:=302) (joinN (d:=301) (joinH (d:=0) (joinN (d:=300) rangeL0d0n300k15h15 rangeL0d0n301k15h15) rangeL1d1n300k15h15) rangeL1d0n302k15h15) (joinH (d:=0) rangeL0d0n303k15h15 rangeL1d1n303k15h15)) rangeL3d2n300k15h15) (joinH (d:=1) (joinN (d:=306) rangeL1d0n305k15h15 (joinH (d:=0) rangeL0d0n307k15h15 rangeL1d1n307k15h15)) rangeL3d2n305k15h15)) rangeL7d4n300k15h15) (joinH (d:=3) (joinN (d:=313) (joinH (d:=1) (joinN (d:=311) rangeL1d0n309k15h15 rangeL1d0n312k15h15) rangeL3d2n309k15h15) (joinH (d:=1) rangeL1d0n314k15h15 rangeL3d2n314k15h15)) rangeL7d4n309k15h15)) rangeL14d8n300k15h15) (joinH (d:=7) (joinN (d:=326) (joinH (d:=3) (joinN (d:=322) rangeL3d0n318k15h15 rangeL3d0n323k15h15) rangeL7d4n318k15h15) (joinH (d:=3) rangeL3d0n327k15h15 rangeL7d4n327k15h15)) rangeL14d8n318k15h15)) rangeL28d15n300k15h15) (joinH (d:=14) (joinN (d:=351) (joinH (d:=7) (joinN (d:=343) (joinH (d:=3) rangeL3d0n335k15h15 rangeL7d4n335k15h15) (joinH (d:=3) rangeL3d0n344k15h15 rangeL7d4n344k15h15)) rangeL14d8n335k15h15) (joinH (d:=7) (joinN (d:=360) (joinH (d:=3) rangeL3d0n352k15h15 rangeL7d4n352k15h15) (joinH (d:=3) rangeL3d0n361k15h15 rangeL7d4n361k15h15)) rangeL14d8n352k15h15)) rangeL28d15n335k15h15))

end ShortBound.BayLightRange
end Conjectures.Erdos272
