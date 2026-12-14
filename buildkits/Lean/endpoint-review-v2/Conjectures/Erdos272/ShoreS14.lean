module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.ShoalTableS0d0n300k14h14
public import Conjectures.Erdos272.ShoalTableS0d0n301k14h14
public import Conjectures.Erdos272.ShoalTableS1d0n300k14h14
public import Conjectures.Erdos272.ShoalTableS1d0n301k14h14
public import Conjectures.Erdos272.ShoalTableS1d0n302k14h14
public import Conjectures.Erdos272.ShoalTableS1d0n303k14h14
public import Conjectures.Erdos272.ShoalTableS3d1n300k14h14
public import Conjectures.Erdos272.ShoalTableS1d0n305k14h14
public import Conjectures.Erdos272.ShoalTableS1d0n307k14h14
public import Conjectures.Erdos272.ShoalTableS3d1n305k14h14
public import Conjectures.Erdos272.ShoalTableS7d3n300k14h14
public import Conjectures.Erdos272.ShoalTableS1d0n309k14h14
public import Conjectures.Erdos272.ShoalTableS1d0n312k14h14
public import Conjectures.Erdos272.ShoalTableS3d1n309k14h14
public import Conjectures.Erdos272.ShoalTableS3d0n314k14h14
public import Conjectures.Erdos272.ShoalTableS7d3n309k14h14
public import Conjectures.Erdos272.ShoalTableS14d7n300k14h14
public import Conjectures.Erdos272.ShoalTableS3d0n318k14h14
public import Conjectures.Erdos272.ShoalTableS7d3n318k14h14
public import Conjectures.Erdos272.ShoalTableS3d0n327k14h14
public import Conjectures.Erdos272.ShoalTableS7d3n327k14h14
public import Conjectures.Erdos272.ShoalTableS14d7n318k14h14
public import Conjectures.Erdos272.ShoalTableS29d14n300k14h14
public import Conjectures.Erdos272.ShoalTableS3d0n335k14h14
public import Conjectures.Erdos272.ShoalTableS7d3n335k14h14
public import Conjectures.Erdos272.ShoalTableS3d0n344k14h14
public import Conjectures.Erdos272.ShoalTableS7d3n344k14h14
public import Conjectures.Erdos272.ShoalTableS14d7n335k14h14
public import Conjectures.Erdos272.ShoalTableS7d0n352k14h14
public import Conjectures.Erdos272.ShoalTableS7d0n361k14h14
public import Conjectures.Erdos272.ShoalTableS14d7n352k14h14
public import Conjectures.Erdos272.ShoalTableS29d14n335k14h14

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.ShoalCheck

theorem shoreS14 : Section true 29 0 300 368 14 14 :=
  (joinN (d:=334) (joinH (d:=14) (joinN (d:=317) (joinH (d:=7) (joinN (d:=308) (joinH (d:=3) (joinN (d:=304) (joinH (d:=1) (joinN (d:=302) (joinN (d:=301) (joinH (d:=0) (joinN (d:=300) rangeS0d0n300k14h14 rangeS0d0n301k14h14) (joinN (d:=300) rangeS1d0n300k14h14 rangeS1d0n301k14h14)) rangeS1d0n302k14h14) rangeS1d0n303k14h14) rangeS3d1n300k14h14) (joinH (d:=1) (joinN (d:=306) rangeS1d0n305k14h14 rangeS1d0n307k14h14) rangeS3d1n305k14h14)) rangeS7d3n300k14h14) (joinH (d:=3) (joinN (d:=313) (joinH (d:=1) (joinN (d:=311) rangeS1d0n309k14h14 rangeS1d0n312k14h14) rangeS3d1n309k14h14) rangeS3d0n314k14h14) rangeS7d3n309k14h14)) rangeS14d7n300k14h14) (joinH (d:=7) (joinN (d:=326) (joinH (d:=3) rangeS3d0n318k14h14 rangeS7d3n318k14h14) (joinH (d:=3) rangeS3d0n327k14h14 rangeS7d3n327k14h14)) rangeS14d7n318k14h14)) rangeS29d14n300k14h14) (joinH (d:=14) (joinN (d:=351) (joinH (d:=7) (joinN (d:=343) (joinH (d:=3) rangeS3d0n335k14h14 rangeS7d3n335k14h14) (joinH (d:=3) rangeS3d0n344k14h14 rangeS7d3n344k14h14)) rangeS14d7n335k14h14) (joinH (d:=7) (joinN (d:=360) rangeS7d0n352k14h14 rangeS7d0n361k14h14) rangeS14d7n352k14h14)) rangeS29d14n335k14h14))

end ShortBound.ShoalCheck
end Conjectures.Erdos272
