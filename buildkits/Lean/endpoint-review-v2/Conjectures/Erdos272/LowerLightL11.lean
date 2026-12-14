module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.GulfLightTableL0d0n318k11h11
public import Conjectures.Erdos272.GulfLightTableL1d1n318k11h11
public import Conjectures.Erdos272.GulfLightTableL1d0n320k11h11
public import Conjectures.Erdos272.GulfLightTableL2d2n318k11h11
public import Conjectures.Erdos272.GulfLightTableL0d0n321k11h11
public import Conjectures.Erdos272.GulfLightTableL1d1n321k11h11
public import Conjectures.Erdos272.GulfLightTableL2d2n321k11h11
public import Conjectures.Erdos272.GulfLightTableL4d3n318k11h11
public import Conjectures.Erdos272.GulfLightTableL1d0n323k11h11
public import Conjectures.Erdos272.GulfLightTableL1d0n325k11h11
public import Conjectures.Erdos272.GulfLightTableL2d2n323k11h11
public import Conjectures.Erdos272.GulfLightTableL4d3n323k11h11
public import Conjectures.Erdos272.GulfLightTableL8d5n318k11h11
public import Conjectures.Erdos272.GulfLightTableL2d0n327k11h11
public import Conjectures.Erdos272.GulfLightTableL2d0n330k11h11
public import Conjectures.Erdos272.GulfLightTableL4d3n327k11h11
public import Conjectures.Erdos272.GulfLightTableL4d0n332k11h11
public import Conjectures.Erdos272.GulfLightTableL8d5n327k11h11
public import Conjectures.Erdos272.GulfLightTableL17d9n318k11h11
public import Conjectures.Erdos272.GulfLightTableL17d9n327k11h11
public import Conjectures.Erdos272.GulfLightTableL26d18n318k11h11
public import Conjectures.Erdos272.GulfLightTableL26d18n327k11h11
public import Conjectures.Erdos272.GulfLightTableL34d27n318k11h11

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.GulfLightRange

theorem lowerL11 : Section 34 0 318 335 11 11 :=
  (joinH (d:=17) (joinH (d:=8) (joinN (d:=326) (joinH (d:=4) (joinN (d:=322) (joinH (d:=2) (joinN (d:=320) (joinH (d:=1) (joinN (d:=319) (joinH (d:=0) rangeL0d0n318k11h11 rangeL1d1n318k11h11) rangeL1d0n320k11h11) rangeL2d2n318k11h11) (joinH (d:=1) (joinH (d:=0) rangeL0d0n321k11h11 rangeL1d1n321k11h11) rangeL2d2n321k11h11)) rangeL4d3n318k11h11) (joinH (d:=2) (joinH (d:=1) (joinN (d:=324) rangeL1d0n323k11h11 rangeL1d0n325k11h11) rangeL2d2n323k11h11) rangeL4d3n323k11h11)) rangeL8d5n318k11h11) (joinH (d:=4) (joinN (d:=331) (joinH (d:=2) (joinN (d:=329) rangeL2d0n327k11h11 rangeL2d0n330k11h11) rangeL4d3n327k11h11) rangeL4d0n332k11h11) rangeL8d5n327k11h11)) (joinN (d:=326) rangeL17d9n318k11h11 rangeL17d9n327k11h11)) (joinH (d:=26) (joinN (d:=326) rangeL26d18n318k11h11 rangeL26d18n327k11h11) rangeL34d27n318k11h11))

end ShortBound.GulfLightRange
end Conjectures.Erdos272
