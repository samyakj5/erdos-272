module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.CanalTableR4d0n300k12h12
public import Conjectures.Erdos272.CanalTableR8d5n300k12h12
public import Conjectures.Erdos272.CanalTableR4d0n309k12h12
public import Conjectures.Erdos272.CanalTableR8d5n309k12h12
public import Conjectures.Erdos272.CanalTableR16d9n300k12h12
public import Conjectures.Erdos272.CanalTableR16d9n309k12h12
public import Conjectures.Erdos272.CanalTableR8d0n318k12h12
public import Conjectures.Erdos272.CanalTableR8d0n327k12h12
public import Conjectures.Erdos272.CanalTableR16d9n318k12h12
public import Conjectures.Erdos272.CanalTableR33d17n300k12h12
public import Conjectures.Erdos272.CanalTableR16d0n335k12h12
public import Conjectures.Erdos272.CanalTableR16d0n352k12h12
public import Conjectures.Erdos272.CanalTableR33d17n335k12h12

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.CanalCheck

theorem shoreR12 : Section true 33 0 300 368 12 12 :=
  (joinN (d:=334) (joinH (d:=16) (joinN (d:=317) (joinH (d:=8) (joinN (d:=308) (joinH (d:=4) rangeR4d0n300k12h12 rangeR8d5n300k12h12) (joinH (d:=4) rangeR4d0n309k12h12 rangeR8d5n309k12h12)) (joinN (d:=308) rangeR16d9n300k12h12 rangeR16d9n309k12h12)) (joinH (d:=8) (joinN (d:=326) rangeR8d0n318k12h12 rangeR8d0n327k12h12) rangeR16d9n318k12h12)) rangeR33d17n300k12h12) (joinH (d:=16) (joinN (d:=351) rangeR16d0n335k12h12 rangeR16d0n352k12h12) rangeR33d17n335k12h12))

end ShortBound.CanalCheck
end Conjectures.Erdos272
