module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.CanalTableD0d0n300k14h14
public import Conjectures.Erdos272.CanalTableD1d1n300k14h14
public import Conjectures.Erdos272.CanalTableD0d0n302k14h14
public import Conjectures.Erdos272.CanalTableD1d1n302k14h14
public import Conjectures.Erdos272.CanalTableD0d0n303k14h14
public import Conjectures.Erdos272.CanalTableD0d0n304k14h14
public import Conjectures.Erdos272.CanalTableD1d1n303k14h14
public import Conjectures.Erdos272.CanalTableD3d2n300k14h14
public import Conjectures.Erdos272.CanalTableD0d0n305k14h14
public import Conjectures.Erdos272.CanalTableD0d0n306k14h14
public import Conjectures.Erdos272.CanalTableD1d1n305k14h14
public import Conjectures.Erdos272.CanalTableD0d0n307k14h14
public import Conjectures.Erdos272.CanalTableD0d0n308k14h14
public import Conjectures.Erdos272.CanalTableD1d1n307k14h14
public import Conjectures.Erdos272.CanalTableD3d2n305k14h14
public import Conjectures.Erdos272.CanalTableD7d4n300k14h14
public import Conjectures.Erdos272.CanalTableD0d0n309k14h14
public import Conjectures.Erdos272.CanalTableD0d0n310k14h14
public import Conjectures.Erdos272.CanalTableD1d1n309k14h14
public import Conjectures.Erdos272.CanalTableD1d0n311k14h14
public import Conjectures.Erdos272.CanalTableD0d0n312k14h14
public import Conjectures.Erdos272.CanalTableD1d1n312k14h14
public import Conjectures.Erdos272.CanalTableD3d2n309k14h14
public import Conjectures.Erdos272.CanalTableD1d0n314k14h14
public import Conjectures.Erdos272.CanalTableD1d0n316k14h14
public import Conjectures.Erdos272.CanalTableD3d2n314k14h14
public import Conjectures.Erdos272.CanalTableD7d4n309k14h14
public import Conjectures.Erdos272.CanalTableD14d8n300k14h14
public import Conjectures.Erdos272.CanalTableD1d0n318k14h14
public import Conjectures.Erdos272.CanalTableD3d2n318k14h14
public import Conjectures.Erdos272.CanalTableD3d0n323k14h14
public import Conjectures.Erdos272.CanalTableD7d4n318k14h14
public import Conjectures.Erdos272.CanalTableD1d0n327k14h14
public import Conjectures.Erdos272.CanalTableD3d2n327k14h14
public import Conjectures.Erdos272.CanalTableD7d4n327k14h14
public import Conjectures.Erdos272.CanalTableD14d8n318k14h14
public import Conjectures.Erdos272.CanalTableD29d15n300k14h14
public import Conjectures.Erdos272.CanalTableD3d0n335k14h14
public import Conjectures.Erdos272.CanalTableD7d4n335k14h14
public import Conjectures.Erdos272.CanalTableD3d0n344k14h14
public import Conjectures.Erdos272.CanalTableD7d4n344k14h14
public import Conjectures.Erdos272.CanalTableD14d8n335k14h14
public import Conjectures.Erdos272.CanalTableD7d0n352k14h14
public import Conjectures.Erdos272.CanalTableD7d0n361k14h14
public import Conjectures.Erdos272.CanalTableD14d8n352k14h14
public import Conjectures.Erdos272.CanalTableD29d15n335k14h14
public import Conjectures.Erdos272.Lock301TableD0d0n301k14h14

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.CanalCheck

theorem shoreD14 : Section false 29 0 300 368 14 14 :=
  (joinN (d:=334) (joinH (d:=14) (joinN (d:=317) (joinH (d:=7) (joinN (d:=308) (joinH (d:=3) (joinN (d:=304) (joinH (d:=1) (joinN (d:=302) (joinN (d:=301) (joinH (d:=0) (joinN (d:=300) rangeD0d0n300k14h14 ShortBound.Lock301Check.rangeD0d0n301k14h14) rangeD1d1n300k14h14) (joinH (d:=0) rangeD0d0n302k14h14 rangeD1d1n302k14h14)) (joinH (d:=0) (joinN (d:=303) rangeD0d0n303k14h14 rangeD0d0n304k14h14) rangeD1d1n303k14h14)) rangeD3d2n300k14h14) (joinH (d:=1) (joinN (d:=306) (joinH (d:=0) (joinN (d:=305) rangeD0d0n305k14h14 rangeD0d0n306k14h14) rangeD1d1n305k14h14) (joinH (d:=0) (joinN (d:=307) rangeD0d0n307k14h14 rangeD0d0n308k14h14) rangeD1d1n307k14h14)) rangeD3d2n305k14h14)) rangeD7d4n300k14h14) (joinH (d:=3) (joinN (d:=313) (joinH (d:=1) (joinN (d:=311) (joinN (d:=310) (joinH (d:=0) (joinN (d:=309) rangeD0d0n309k14h14 rangeD0d0n310k14h14) rangeD1d1n309k14h14) rangeD1d0n311k14h14) (joinH (d:=0) rangeD0d0n312k14h14 rangeD1d1n312k14h14)) rangeD3d2n309k14h14) (joinH (d:=1) (joinN (d:=315) rangeD1d0n314k14h14 rangeD1d0n316k14h14) rangeD3d2n314k14h14)) rangeD7d4n309k14h14)) rangeD14d8n300k14h14) (joinH (d:=7) (joinN (d:=326) (joinH (d:=3) (joinN (d:=322) (joinH (d:=1) rangeD1d0n318k14h14 rangeD3d2n318k14h14) rangeD3d0n323k14h14) rangeD7d4n318k14h14) (joinH (d:=3) (joinH (d:=1) rangeD1d0n327k14h14 rangeD3d2n327k14h14) rangeD7d4n327k14h14)) rangeD14d8n318k14h14)) rangeD29d15n300k14h14) (joinH (d:=14) (joinN (d:=351) (joinH (d:=7) (joinN (d:=343) (joinH (d:=3) rangeD3d0n335k14h14 rangeD7d4n335k14h14) (joinH (d:=3) rangeD3d0n344k14h14 rangeD7d4n344k14h14)) rangeD14d8n335k14h14) (joinH (d:=7) (joinN (d:=360) rangeD7d0n352k14h14 rangeD7d0n361k14h14) rangeD14d8n352k14h14)) rangeD29d15n335k14h14))

end ShortBound.CanalCheck
end Conjectures.Erdos272
