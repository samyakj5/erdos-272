module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.CanalTableR1d0n300k11h11
public import Conjectures.Erdos272.CanalTableR2d2n300k11h11
public import Conjectures.Erdos272.CanalTableR4d3n300k11h11
public import Conjectures.Erdos272.CanalTableR2d0n305k11h11
public import Conjectures.Erdos272.CanalTableR4d3n305k11h11
public import Conjectures.Erdos272.CanalTableR8d5n300k11h11
public import Conjectures.Erdos272.CanalTableR8d0n309k11h11
public import Conjectures.Erdos272.CanalTableR17d9n300k11h11
public import Conjectures.Erdos272.CanalTableR17d9n309k11h11
public import Conjectures.Erdos272.CanalTableR8d0n318k11h11
public import Conjectures.Erdos272.CanalTableR17d9n318k11h11
public import Conjectures.Erdos272.CanalTableR26d18n300k11h11
public import Conjectures.Erdos272.CanalTableR26d18n309k11h11
public import Conjectures.Erdos272.CanalTableR34d27n300k11h11
public import Conjectures.Erdos272.CanalTableR26d18n318k11h11
public import Conjectures.Erdos272.CanalTableR34d27n318k11h11
public import Conjectures.Erdos272.CanalTableR17d0n335k11h11
public import Conjectures.Erdos272.CanalTableR26d18n335k11h11
public import Conjectures.Erdos272.CanalTableR34d27n335k11h11
public import Conjectures.Erdos272.CanalTableR34d18n352k11h11

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.CanalCheck

theorem shoreR11 : Section true 34 0 300 368 11 11 :=
  (joinN (d:=334) (joinH (d:=17) (joinN (d:=317) (joinH (d:=8) (joinN (d:=308) (joinH (d:=4) (joinN (d:=304) (joinH (d:=2) (joinH (d:=1) rangeR1d0n300k11h11 rangeR2d2n300k11h11) rangeR4d3n300k11h11) (joinH (d:=2) rangeR2d0n305k11h11 rangeR4d3n305k11h11)) rangeR8d5n300k11h11) rangeR8d0n309k11h11) (joinN (d:=308) rangeR17d9n300k11h11 rangeR17d9n309k11h11)) (joinH (d:=8) rangeR8d0n318k11h11 rangeR17d9n318k11h11)) (joinN (d:=317) (joinH (d:=26) (joinN (d:=308) rangeR26d18n300k11h11 rangeR26d18n309k11h11) rangeR34d27n300k11h11) (joinH (d:=26) rangeR26d18n318k11h11 rangeR34d27n318k11h11))) (joinH (d:=17) rangeR17d0n335k11h11 (joinN (d:=351) (joinH (d:=26) rangeR26d18n335k11h11 rangeR34d27n335k11h11) rangeR34d18n352k11h11)))

end ShortBound.CanalCheck
end Conjectures.Erdos272
