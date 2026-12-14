module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.ShoalTableS7d0n300k15h15
public import Conjectures.Erdos272.ShoalTableS7d0n309k15h15
public import Conjectures.Erdos272.ShoalTableS14d7n300k15h15
public import Conjectures.Erdos272.ShoalTableS7d0n318k15h15
public import Conjectures.Erdos272.ShoalTableS7d0n327k15h15
public import Conjectures.Erdos272.ShoalTableS14d7n318k15h15
public import Conjectures.Erdos272.ShoalTableS28d14n300k15h15
public import Conjectures.Erdos272.ShoalTableS7d0n335k15h15
public import Conjectures.Erdos272.ShoalTableS7d0n344k15h15
public import Conjectures.Erdos272.ShoalTableS14d7n335k15h15
public import Conjectures.Erdos272.ShoalTableS7d0n352k15h15
public import Conjectures.Erdos272.ShoalTableS14d7n352k15h15
public import Conjectures.Erdos272.ShoalTableS28d14n335k15h15

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.ShoalCheck

theorem shoreS15 : Section true 28 0 300 368 15 15 :=
  (joinN (d:=334) (joinH (d:=14) (joinN (d:=317) (joinH (d:=7) (joinN (d:=308) rangeS7d0n300k15h15 rangeS7d0n309k15h15) rangeS14d7n300k15h15) (joinH (d:=7) (joinN (d:=326) rangeS7d0n318k15h15 rangeS7d0n327k15h15) rangeS14d7n318k15h15)) rangeS28d14n300k15h15) (joinH (d:=14) (joinN (d:=351) (joinH (d:=7) (joinN (d:=343) rangeS7d0n335k15h15 rangeS7d0n344k15h15) rangeS14d7n335k15h15) (joinH (d:=7) rangeS7d0n352k15h15 rangeS14d7n352k15h15)) rangeS28d14n335k15h15))

end ShortBound.ShoalCheck
end Conjectures.Erdos272
