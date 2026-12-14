module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.CanalTableD0d0n300k13h13
public import Conjectures.Erdos272.CanalTableD0d0n301k13h13
public import Conjectures.Erdos272.CanalTableD1d1n300k13h13
public import Conjectures.Erdos272.CanalTableD1d0n302k13h13
public import Conjectures.Erdos272.CanalTableD2d2n300k13h13
public import Conjectures.Erdos272.CanalTableD1d0n303k13h13
public import Conjectures.Erdos272.CanalTableD2d2n303k13h13
public import Conjectures.Erdos272.CanalTableD4d3n300k13h13
public import Conjectures.Erdos272.CanalTableD1d0n305k13h13
public import Conjectures.Erdos272.CanalTableD1d0n307k13h13
public import Conjectures.Erdos272.CanalTableD2d2n305k13h13
public import Conjectures.Erdos272.CanalTableD4d3n305k13h13
public import Conjectures.Erdos272.CanalTableD8d5n300k13h13
public import Conjectures.Erdos272.CanalTableD2d0n309k13h13
public import Conjectures.Erdos272.CanalTableD2d0n312k13h13
public import Conjectures.Erdos272.CanalTableD4d3n309k13h13
public import Conjectures.Erdos272.CanalTableD2d0n314k13h13
public import Conjectures.Erdos272.CanalTableD4d3n314k13h13
public import Conjectures.Erdos272.CanalTableD8d5n309k13h13
public import Conjectures.Erdos272.CanalTableD16d9n300k13h13
public import Conjectures.Erdos272.CanalTableD4d0n318k13h13
public import Conjectures.Erdos272.CanalTableD4d0n323k13h13
public import Conjectures.Erdos272.CanalTableD8d5n318k13h13
public import Conjectures.Erdos272.CanalTableD4d0n327k13h13
public import Conjectures.Erdos272.CanalTableD8d5n327k13h13
public import Conjectures.Erdos272.CanalTableD16d9n318k13h13
public import Conjectures.Erdos272.CanalTableD32d17n300k13h13
public import Conjectures.Erdos272.CanalTableD4d0n335k13h13
public import Conjectures.Erdos272.CanalTableD8d5n335k13h13
public import Conjectures.Erdos272.CanalTableD8d0n344k13h13
public import Conjectures.Erdos272.CanalTableD16d9n335k13h13
public import Conjectures.Erdos272.CanalTableD16d0n352k13h13
public import Conjectures.Erdos272.CanalTableD32d17n335k13h13

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.CanalCheck

theorem shoreD13 : Section false 32 0 300 368 13 13 :=
  (joinN (d:=334) (joinH (d:=16) (joinN (d:=317) (joinH (d:=8) (joinN (d:=308) (joinH (d:=4) (joinN (d:=304) (joinH (d:=2) (joinN (d:=302) (joinH (d:=1) (joinN (d:=301) (joinH (d:=0) (joinN (d:=300) rangeD0d0n300k13h13 rangeD0d0n301k13h13) rangeD1d1n300k13h13) rangeD1d0n302k13h13) rangeD2d2n300k13h13) (joinH (d:=1) rangeD1d0n303k13h13 rangeD2d2n303k13h13)) rangeD4d3n300k13h13) (joinH (d:=2) (joinH (d:=1) (joinN (d:=306) rangeD1d0n305k13h13 rangeD1d0n307k13h13) rangeD2d2n305k13h13) rangeD4d3n305k13h13)) rangeD8d5n300k13h13) (joinH (d:=4) (joinN (d:=313) (joinH (d:=2) (joinN (d:=311) rangeD2d0n309k13h13 rangeD2d0n312k13h13) rangeD4d3n309k13h13) (joinH (d:=2) rangeD2d0n314k13h13 rangeD4d3n314k13h13)) rangeD8d5n309k13h13)) rangeD16d9n300k13h13) (joinH (d:=8) (joinN (d:=326) (joinH (d:=4) (joinN (d:=322) rangeD4d0n318k13h13 rangeD4d0n323k13h13) rangeD8d5n318k13h13) (joinH (d:=4) rangeD4d0n327k13h13 rangeD8d5n327k13h13)) rangeD16d9n318k13h13)) rangeD32d17n300k13h13) (joinH (d:=16) (joinN (d:=351) (joinH (d:=8) (joinN (d:=343) (joinH (d:=4) rangeD4d0n335k13h13 rangeD8d5n335k13h13) rangeD8d0n344k13h13) rangeD16d9n335k13h13) rangeD16d0n352k13h13) rangeD32d17n335k13h13))

end ShortBound.CanalCheck
end Conjectures.Erdos272
