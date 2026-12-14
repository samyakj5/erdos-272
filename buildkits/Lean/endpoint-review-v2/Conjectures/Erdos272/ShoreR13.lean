module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.CanalTableR0d0n300k13h13
public import Conjectures.Erdos272.CanalTableR1d1n300k13h13
public import Conjectures.Erdos272.CanalTableR1d0n302k13h13
public import Conjectures.Erdos272.CanalTableR2d2n300k13h13
public import Conjectures.Erdos272.CanalTableR2d0n303k13h13
public import Conjectures.Erdos272.CanalTableR4d3n300k13h13
public import Conjectures.Erdos272.CanalTableR2d0n305k13h13
public import Conjectures.Erdos272.CanalTableR4d3n305k13h13
public import Conjectures.Erdos272.CanalTableR8d5n300k13h13
public import Conjectures.Erdos272.CanalTableR2d0n309k13h13
public import Conjectures.Erdos272.CanalTableR4d3n309k13h13
public import Conjectures.Erdos272.CanalTableR4d0n314k13h13
public import Conjectures.Erdos272.CanalTableR8d5n309k13h13
public import Conjectures.Erdos272.CanalTableR16d9n300k13h13
public import Conjectures.Erdos272.CanalTableR4d0n318k13h13
public import Conjectures.Erdos272.CanalTableR8d5n318k13h13
public import Conjectures.Erdos272.CanalTableR4d0n327k13h13
public import Conjectures.Erdos272.CanalTableR8d5n327k13h13
public import Conjectures.Erdos272.CanalTableR16d9n318k13h13
public import Conjectures.Erdos272.CanalTableR32d17n300k13h13
public import Conjectures.Erdos272.CanalTableR8d0n335k13h13
public import Conjectures.Erdos272.CanalTableR8d0n344k13h13
public import Conjectures.Erdos272.CanalTableR16d9n335k13h13
public import Conjectures.Erdos272.CanalTableR16d0n352k13h13
public import Conjectures.Erdos272.CanalTableR32d17n335k13h13

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.CanalCheck

theorem shoreR13 : Section true 32 0 300 368 13 13 :=
  (joinN (d:=334) (joinH (d:=16) (joinN (d:=317) (joinH (d:=8) (joinN (d:=308) (joinH (d:=4) (joinN (d:=304) (joinH (d:=2) (joinN (d:=302) (joinH (d:=1) (joinN (d:=301) (joinH (d:=0) rangeR0d0n300k13h13 rangeR1d1n300k13h13) rangeR1d0n302k13h13) rangeR2d2n300k13h13) rangeR2d0n303k13h13) rangeR4d3n300k13h13) (joinH (d:=2) rangeR2d0n305k13h13 rangeR4d3n305k13h13)) rangeR8d5n300k13h13) (joinH (d:=4) (joinN (d:=313) (joinH (d:=2) rangeR2d0n309k13h13 rangeR4d3n309k13h13) rangeR4d0n314k13h13) rangeR8d5n309k13h13)) rangeR16d9n300k13h13) (joinH (d:=8) (joinN (d:=326) (joinH (d:=4) rangeR4d0n318k13h13 rangeR8d5n318k13h13) (joinH (d:=4) rangeR4d0n327k13h13 rangeR8d5n327k13h13)) rangeR16d9n318k13h13)) rangeR32d17n300k13h13) (joinH (d:=16) (joinN (d:=351) (joinH (d:=8) (joinN (d:=343) rangeR8d0n335k13h13 rangeR8d0n344k13h13) rangeR16d9n335k13h13) rangeR16d0n352k13h13) rangeR32d17n335k13h13))

end ShortBound.CanalCheck
end Conjectures.Erdos272
