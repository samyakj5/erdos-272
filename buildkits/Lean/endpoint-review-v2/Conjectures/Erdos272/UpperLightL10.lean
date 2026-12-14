module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.BayLightTableL1d0n300k10h10
public import Conjectures.Erdos272.BayLightTableL2d2n300k10h10
public import Conjectures.Erdos272.BayLightTableL2d0n303k10h10
public import Conjectures.Erdos272.BayLightTableL4d3n300k10h10
public import Conjectures.Erdos272.BayLightTableL4d0n305k10h10
public import Conjectures.Erdos272.BayLightTableL8d5n300k10h10
public import Conjectures.Erdos272.BayLightTableL4d0n309k10h10
public import Conjectures.Erdos272.BayLightTableL8d5n309k10h10
public import Conjectures.Erdos272.BayLightTableL13d9n300k10h10
public import Conjectures.Erdos272.BayLightTableL17d14n300k10h10
public import Conjectures.Erdos272.BayLightTableL17d9n309k10h10
public import Conjectures.Erdos272.BayLightTableL8d0n318k10h10
public import Conjectures.Erdos272.BayLightTableL8d0n327k10h10
public import Conjectures.Erdos272.BayLightTableL17d9n318k10h10
public import Conjectures.Erdos272.BayLightTableL17d9n327k10h10
public import Conjectures.Erdos272.BayLightTableL8d0n335k10h10
public import Conjectures.Erdos272.BayLightTableL17d9n335k10h10
public import Conjectures.Erdos272.BayLightTableL17d9n352k10h10
public import Conjectures.Erdos272.BayLightTableL22d18n300k10h10
public import Conjectures.Erdos272.BayLightTableL26d23n300k10h10
public import Conjectures.Erdos272.BayLightTableL22d18n309k10h10
public import Conjectures.Erdos272.BayLightTableL26d23n309k10h10
public import Conjectures.Erdos272.BayLightTableL35d27n300k10h10
public import Conjectures.Erdos272.BayLightTableL26d18n318k10h10
public import Conjectures.Erdos272.BayLightTableL26d18n327k10h10
public import Conjectures.Erdos272.BayLightTableL35d27n318k10h10
public import Conjectures.Erdos272.BayLightTableL26d18n335k10h10
public import Conjectures.Erdos272.BayLightTableL26d18n344k10h10
public import Conjectures.Erdos272.BayLightTableL26d18n352k10h10
public import Conjectures.Erdos272.BayLightTableL35d27n335k10h10
public import Conjectures.Erdos272.BayLightTableL35d27n352k10h10

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.BayLightRange

theorem upperL10 : Section 35 0 300 368 10 10 :=
  (joinH (d:=17) (joinN (d:=334) (joinN (d:=317) (joinH (d:=8) (joinN (d:=308) (joinH (d:=4) (joinN (d:=304) (joinH (d:=2) (joinN (d:=302) (joinH (d:=1) rangeL1d0n300k10h10 rangeL2d2n300k10h10) rangeL2d0n303k10h10) rangeL4d3n300k10h10) rangeL4d0n305k10h10) rangeL8d5n300k10h10) (joinH (d:=4) rangeL4d0n309k10h10 rangeL8d5n309k10h10)) (joinN (d:=308) (joinH (d:=13) rangeL13d9n300k10h10 rangeL17d14n300k10h10) rangeL17d9n309k10h10)) (joinH (d:=8) (joinN (d:=326) rangeL8d0n318k10h10 rangeL8d0n327k10h10) (joinN (d:=326) rangeL17d9n318k10h10 rangeL17d9n327k10h10))) (joinH (d:=8) rangeL8d0n335k10h10 (joinN (d:=351) rangeL17d9n335k10h10 rangeL17d9n352k10h10))) (joinN (d:=334) (joinN (d:=317) (joinH (d:=26) (joinN (d:=308) (joinH (d:=22) rangeL22d18n300k10h10 rangeL26d23n300k10h10) (joinH (d:=22) rangeL22d18n309k10h10 rangeL26d23n309k10h10)) rangeL35d27n300k10h10) (joinH (d:=26) (joinN (d:=326) rangeL26d18n318k10h10 rangeL26d18n327k10h10) rangeL35d27n318k10h10)) (joinH (d:=26) (joinN (d:=351) (joinN (d:=343) rangeL26d18n335k10h10 rangeL26d18n344k10h10) rangeL26d18n352k10h10) (joinN (d:=351) rangeL35d27n335k10h10 rangeL35d27n352k10h10))))

end ShortBound.BayLightRange
end Conjectures.Erdos272
