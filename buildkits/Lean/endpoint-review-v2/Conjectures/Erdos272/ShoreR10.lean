module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.CanalTableR8d0n300k10h10
public import Conjectures.Erdos272.CanalTableR17d9n300k10h10
public import Conjectures.Erdos272.CanalTableR17d0n318k10h10
public import Conjectures.Erdos272.CanalTableR17d0n335k10h10
public import Conjectures.Erdos272.CanalTableR26d18n300k10h10
public import Conjectures.Erdos272.CanalTableR26d18n309k10h10
public import Conjectures.Erdos272.CanalTableR35d27n300k10h10
public import Conjectures.Erdos272.CanalTableR26d18n318k10h10
public import Conjectures.Erdos272.CanalTableR26d18n327k10h10
public import Conjectures.Erdos272.CanalTableR35d27n318k10h10
public import Conjectures.Erdos272.CanalTableR26d18n335k10h10
public import Conjectures.Erdos272.CanalTableR26d18n352k10h10
public import Conjectures.Erdos272.CanalTableR35d27n335k10h10
public import Conjectures.Erdos272.CanalTableR35d27n352k10h10

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.CanalCheck

theorem shoreR10 : Section true 35 0 300 368 10 10 :=
  (joinH (d:=17) (joinN (d:=334) (joinN (d:=317) (joinH (d:=8) rangeR8d0n300k10h10 rangeR17d9n300k10h10) rangeR17d0n318k10h10) rangeR17d0n335k10h10) (joinN (d:=334) (joinN (d:=317) (joinH (d:=26) (joinN (d:=308) rangeR26d18n300k10h10 rangeR26d18n309k10h10) rangeR35d27n300k10h10) (joinH (d:=26) (joinN (d:=326) rangeR26d18n318k10h10 rangeR26d18n327k10h10) rangeR35d27n318k10h10)) (joinH (d:=26) (joinN (d:=351) rangeR26d18n335k10h10 rangeR26d18n352k10h10) (joinN (d:=351) rangeR35d27n335k10h10 rangeR35d27n352k10h10))))

end ShortBound.CanalCheck
end Conjectures.Erdos272
