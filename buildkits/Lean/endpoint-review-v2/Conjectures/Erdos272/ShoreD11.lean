module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.CanalTableD0d0n300k11h11
public import Conjectures.Erdos272.CanalTableD1d1n300k11h11
public import Conjectures.Erdos272.CanalTableD1d1n301k11h11
public import Conjectures.Erdos272.CanalTableD0d0n302k11h11
public import Conjectures.Erdos272.CanalTableD1d1n302k11h11
public import Conjectures.Erdos272.CanalTableD2d2n300k11h11
public import Conjectures.Erdos272.CanalTableD1d0n303k11h11
public import Conjectures.Erdos272.CanalTableD2d2n303k11h11
public import Conjectures.Erdos272.CanalTableD4d3n300k11h11
public import Conjectures.Erdos272.CanalTableD1d0n305k11h11
public import Conjectures.Erdos272.CanalTableD1d0n307k11h11
public import Conjectures.Erdos272.CanalTableD2d2n305k11h11
public import Conjectures.Erdos272.CanalTableD4d3n305k11h11
public import Conjectures.Erdos272.CanalTableD8d5n300k11h11
public import Conjectures.Erdos272.CanalTableD1d0n309k11h11
public import Conjectures.Erdos272.CanalTableD2d2n309k11h11
public import Conjectures.Erdos272.CanalTableD4d3n309k11h11
public import Conjectures.Erdos272.CanalTableD4d0n314k11h11
public import Conjectures.Erdos272.CanalTableD8d5n309k11h11
public import Conjectures.Erdos272.CanalTableD17d9n300k11h11
public import Conjectures.Erdos272.CanalTableD17d9n309k11h11
public import Conjectures.Erdos272.CanalTableD4d0n318k11h11
public import Conjectures.Erdos272.CanalTableD8d5n318k11h11
public import Conjectures.Erdos272.CanalTableD8d0n327k11h11
public import Conjectures.Erdos272.CanalTableD17d9n318k11h11
public import Conjectures.Erdos272.CanalTableD26d18n300k11h11
public import Conjectures.Erdos272.CanalTableD26d18n309k11h11
public import Conjectures.Erdos272.CanalTableD34d27n300k11h11
public import Conjectures.Erdos272.CanalTableD26d18n318k11h11
public import Conjectures.Erdos272.CanalTableD34d27n318k11h11
public import Conjectures.Erdos272.CanalTableD8d0n335k11h11
public import Conjectures.Erdos272.CanalTableD8d0n352k11h11
public import Conjectures.Erdos272.CanalTableD17d9n335k11h11
public import Conjectures.Erdos272.CanalTableD26d18n335k11h11
public import Conjectures.Erdos272.CanalTableD34d27n335k11h11
public import Conjectures.Erdos272.CanalTableD34d18n352k11h11
public import Conjectures.Erdos272.Lock301TableD0d0n301k11h11

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.CanalCheck

theorem shoreD11 : Section false 34 0 300 368 11 11 :=
  (joinN (d:=334) (joinH (d:=17) (joinN (d:=317) (joinH (d:=8) (joinN (d:=308) (joinH (d:=4) (joinN (d:=304) (joinH (d:=2) (joinN (d:=302) (joinH (d:=1) (joinN (d:=301) (joinH (d:=0) (joinN (d:=300) rangeD0d0n300k11h11 ShortBound.Lock301Check.rangeD0d0n301k11h11) (joinN (d:=300) rangeD1d1n300k11h11 rangeD1d1n301k11h11)) (joinH (d:=0) rangeD0d0n302k11h11 rangeD1d1n302k11h11)) rangeD2d2n300k11h11) (joinH (d:=1) rangeD1d0n303k11h11 rangeD2d2n303k11h11)) rangeD4d3n300k11h11) (joinH (d:=2) (joinH (d:=1) (joinN (d:=306) rangeD1d0n305k11h11 rangeD1d0n307k11h11) rangeD2d2n305k11h11) rangeD4d3n305k11h11)) rangeD8d5n300k11h11) (joinH (d:=4) (joinN (d:=313) (joinH (d:=2) (joinH (d:=1) rangeD1d0n309k11h11 rangeD2d2n309k11h11) rangeD4d3n309k11h11) rangeD4d0n314k11h11) rangeD8d5n309k11h11)) (joinN (d:=308) rangeD17d9n300k11h11 rangeD17d9n309k11h11)) (joinH (d:=8) (joinN (d:=326) (joinH (d:=4) rangeD4d0n318k11h11 rangeD8d5n318k11h11) rangeD8d0n327k11h11) rangeD17d9n318k11h11)) (joinN (d:=317) (joinH (d:=26) (joinN (d:=308) rangeD26d18n300k11h11 rangeD26d18n309k11h11) rangeD34d27n300k11h11) (joinH (d:=26) rangeD26d18n318k11h11 rangeD34d27n318k11h11))) (joinH (d:=17) (joinH (d:=8) (joinN (d:=351) rangeD8d0n335k11h11 rangeD8d0n352k11h11) rangeD17d9n335k11h11) (joinN (d:=351) (joinH (d:=26) rangeD26d18n335k11h11 rangeD34d27n335k11h11) rangeD34d18n352k11h11)))

end ShortBound.CanalCheck
end Conjectures.Erdos272
