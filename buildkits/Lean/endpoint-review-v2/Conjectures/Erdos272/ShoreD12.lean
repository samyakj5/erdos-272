module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.CanalTableD2d0n300k12h12
public import Conjectures.Erdos272.CanalTableD4d3n300k12h12
public import Conjectures.Erdos272.CanalTableD4d0n305k12h12
public import Conjectures.Erdos272.CanalTableD8d5n300k12h12
public import Conjectures.Erdos272.CanalTableD4d0n309k12h12
public import Conjectures.Erdos272.CanalTableD8d5n309k12h12
public import Conjectures.Erdos272.CanalTableD16d9n300k12h12
public import Conjectures.Erdos272.CanalTableD16d9n309k12h12
public import Conjectures.Erdos272.CanalTableD8d0n318k12h12
public import Conjectures.Erdos272.CanalTableD8d0n327k12h12
public import Conjectures.Erdos272.CanalTableD16d9n318k12h12
public import Conjectures.Erdos272.CanalTableD33d17n300k12h12
public import Conjectures.Erdos272.CanalTableD16d0n335k12h12
public import Conjectures.Erdos272.CanalTableD16d0n352k12h12
public import Conjectures.Erdos272.CanalTableD33d17n335k12h12

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.CanalCheck

theorem shoreD12 : Section false 33 0 300 368 12 12 :=
  (joinN (d:=334) (joinH (d:=16) (joinN (d:=317) (joinH (d:=8) (joinN (d:=308) (joinH (d:=4) (joinN (d:=304) (joinH (d:=2) rangeD2d0n300k12h12 rangeD4d3n300k12h12) rangeD4d0n305k12h12) rangeD8d5n300k12h12) (joinH (d:=4) rangeD4d0n309k12h12 rangeD8d5n309k12h12)) (joinN (d:=308) rangeD16d9n300k12h12 rangeD16d9n309k12h12)) (joinH (d:=8) (joinN (d:=326) rangeD8d0n318k12h12 rangeD8d0n327k12h12) rangeD16d9n318k12h12)) rangeD33d17n300k12h12) (joinH (d:=16) (joinN (d:=351) rangeD16d0n335k12h12 rangeD16d0n352k12h12) rangeD33d17n335k12h12))

end ShortBound.CanalCheck
end Conjectures.Erdos272
