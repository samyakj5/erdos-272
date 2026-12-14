module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.SealLightTableL0d0n300k11h11
public import Conjectures.Erdos272.SealLightTableL0d0n301k11h11
public import Conjectures.Erdos272.SealLightTableL1d1n300k11h11
public import Conjectures.Erdos272.SealLightTableL1d0n302k11h11
public import Conjectures.Erdos272.SealLightTableL2d2n300k11h11
public import Conjectures.Erdos272.SealLightTableL1d0n303k11h11
public import Conjectures.Erdos272.SealLightTableL2d2n303k11h11
public import Conjectures.Erdos272.SealLightTableL4d3n300k11h11
public import Conjectures.Erdos272.SealLightTableL4d3n303k11h11
public import Conjectures.Erdos272.SealLightTableL1d0n305k11h11
public import Conjectures.Erdos272.SealLightTableL1d0n307k11h11
public import Conjectures.Erdos272.SealLightTableL2d2n305k11h11
public import Conjectures.Erdos272.SealLightTableL4d3n305k11h11
public import Conjectures.Erdos272.SealLightTableL6d5n300k11h11
public import Conjectures.Erdos272.SealLightTableL8d7n300k11h11
public import Conjectures.Erdos272.SealLightTableL8d5n305k11h11
public import Conjectures.Erdos272.SealLightTableL2d0n309k11h11
public import Conjectures.Erdos272.SealLightTableL2d0n312k11h11
public import Conjectures.Erdos272.SealLightTableL4d3n309k11h11
public import Conjectures.Erdos272.SealLightTableL2d0n314k11h11
public import Conjectures.Erdos272.SealLightTableL4d3n314k11h11
public import Conjectures.Erdos272.SealLightTableL8d5n309k11h11
public import Conjectures.Erdos272.SealLightTableL17d9n300k11h11
public import Conjectures.Erdos272.SealLightTableL17d9n309k11h11
public import Conjectures.Erdos272.SealLightTableL26d18n300k11h11
public import Conjectures.Erdos272.SealLightTableL26d18n309k11h11
public import Conjectures.Erdos272.SealLightTableL34d27n300k11h11

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.SealLightRange

theorem baseL11 : Section 34 0 300 317 11 11 :=
  (joinH (d:=17) (joinH (d:=8) (joinN (d:=308) (joinH (d:=4) (joinN (d:=304) (joinH (d:=2) (joinN (d:=302) (joinH (d:=1) (joinN (d:=301) (joinH (d:=0) (joinN (d:=300) rangeL0d0n300k11h11 rangeL0d0n301k11h11) rangeL1d1n300k11h11) rangeL1d0n302k11h11) rangeL2d2n300k11h11) (joinH (d:=1) rangeL1d0n303k11h11 rangeL2d2n303k11h11)) (joinN (d:=302) rangeL4d3n300k11h11 rangeL4d3n303k11h11)) (joinH (d:=2) (joinH (d:=1) (joinN (d:=306) rangeL1d0n305k11h11 rangeL1d0n307k11h11) rangeL2d2n305k11h11) rangeL4d3n305k11h11)) (joinN (d:=304) (joinH (d:=6) rangeL6d5n300k11h11 rangeL8d7n300k11h11) rangeL8d5n305k11h11)) (joinH (d:=4) (joinN (d:=313) (joinH (d:=2) (joinN (d:=311) rangeL2d0n309k11h11 rangeL2d0n312k11h11) rangeL4d3n309k11h11) (joinH (d:=2) rangeL2d0n314k11h11 rangeL4d3n314k11h11)) rangeL8d5n309k11h11)) (joinN (d:=308) rangeL17d9n300k11h11 rangeL17d9n309k11h11)) (joinH (d:=26) (joinN (d:=308) rangeL26d18n300k11h11 rangeL26d18n309k11h11) rangeL34d27n300k11h11))

end ShortBound.SealLightRange
end Conjectures.Erdos272
