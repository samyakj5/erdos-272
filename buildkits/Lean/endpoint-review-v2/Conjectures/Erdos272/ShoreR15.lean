module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.CanalTableR0d0n300k15h15
public import Conjectures.Erdos272.CanalTableR0d0n301k15h15
public import Conjectures.Erdos272.CanalTableR1d1n300k15h15
public import Conjectures.Erdos272.CanalTableR1d0n302k15h15
public import Conjectures.Erdos272.CanalTableR1d0n303k15h15
public import Conjectures.Erdos272.CanalTableR3d2n300k15h15
public import Conjectures.Erdos272.CanalTableR1d0n305k15h15
public import Conjectures.Erdos272.CanalTableR1d0n307k15h15
public import Conjectures.Erdos272.CanalTableR3d2n305k15h15
public import Conjectures.Erdos272.CanalTableR7d4n300k15h15
public import Conjectures.Erdos272.CanalTableR1d0n309k15h15
public import Conjectures.Erdos272.CanalTableR1d0n312k15h15
public import Conjectures.Erdos272.CanalTableR3d2n309k15h15
public import Conjectures.Erdos272.CanalTableR3d0n314k15h15
public import Conjectures.Erdos272.CanalTableR7d4n309k15h15
public import Conjectures.Erdos272.CanalTableR14d8n300k15h15
public import Conjectures.Erdos272.CanalTableR3d0n318k15h15
public import Conjectures.Erdos272.CanalTableR7d4n318k15h15
public import Conjectures.Erdos272.CanalTableR3d0n327k15h15
public import Conjectures.Erdos272.CanalTableR7d4n327k15h15
public import Conjectures.Erdos272.CanalTableR14d8n318k15h15
public import Conjectures.Erdos272.CanalTableR28d15n300k15h15
public import Conjectures.Erdos272.CanalTableR3d0n335k15h15
public import Conjectures.Erdos272.CanalTableR7d4n335k15h15
public import Conjectures.Erdos272.CanalTableR7d0n344k15h15
public import Conjectures.Erdos272.CanalTableR14d8n335k15h15
public import Conjectures.Erdos272.CanalTableR7d0n352k15h15
public import Conjectures.Erdos272.CanalTableR7d0n361k15h15
public import Conjectures.Erdos272.CanalTableR14d8n352k15h15
public import Conjectures.Erdos272.CanalTableR28d15n335k15h15

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.CanalCheck

theorem shoreR15 : Section true 28 0 300 368 15 15 :=
  (joinN (d:=334) (joinH (d:=14) (joinN (d:=317) (joinH (d:=7) (joinN (d:=308) (joinH (d:=3) (joinN (d:=304) (joinH (d:=1) (joinN (d:=302) (joinN (d:=301) (joinH (d:=0) (joinN (d:=300) rangeR0d0n300k15h15 rangeR0d0n301k15h15) rangeR1d1n300k15h15) rangeR1d0n302k15h15) rangeR1d0n303k15h15) rangeR3d2n300k15h15) (joinH (d:=1) (joinN (d:=306) rangeR1d0n305k15h15 rangeR1d0n307k15h15) rangeR3d2n305k15h15)) rangeR7d4n300k15h15) (joinH (d:=3) (joinN (d:=313) (joinH (d:=1) (joinN (d:=311) rangeR1d0n309k15h15 rangeR1d0n312k15h15) rangeR3d2n309k15h15) rangeR3d0n314k15h15) rangeR7d4n309k15h15)) rangeR14d8n300k15h15) (joinH (d:=7) (joinN (d:=326) (joinH (d:=3) rangeR3d0n318k15h15 rangeR7d4n318k15h15) (joinH (d:=3) rangeR3d0n327k15h15 rangeR7d4n327k15h15)) rangeR14d8n318k15h15)) rangeR28d15n300k15h15) (joinH (d:=14) (joinN (d:=351) (joinH (d:=7) (joinN (d:=343) (joinH (d:=3) rangeR3d0n335k15h15 rangeR7d4n335k15h15) rangeR7d0n344k15h15) rangeR14d8n335k15h15) (joinH (d:=7) (joinN (d:=360) rangeR7d0n352k15h15 rangeR7d0n361k15h15) rangeR14d8n352k15h15)) rangeR28d15n335k15h15))

end ShortBound.CanalCheck
end Conjectures.Erdos272
