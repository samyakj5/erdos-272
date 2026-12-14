module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.BayLightTableL4d0n336k11h11
public import Conjectures.Erdos272.BayLightTableL4d0n341k11h11
public import Conjectures.Erdos272.BayLightTableL8d5n336k11h11
public import Conjectures.Erdos272.BayLightTableL8d0n345k11h11
public import Conjectures.Erdos272.BayLightTableL8d0n353k11h11
public import Conjectures.Erdos272.BayLightTableL17d9n336k11h11
public import Conjectures.Erdos272.BayLightTableL17d9n353k11h11
public import Conjectures.Erdos272.BayLightTableL26d18n336k11h11
public import Conjectures.Erdos272.BayLightTableL34d27n336k11h11
public import Conjectures.Erdos272.BayLightTableL34d18n353k11h11

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.BayLightRange

theorem upperL11 : Section 34 0 336 368 11 11 :=
  (joinH (d:=17) (joinH (d:=8) (joinN (d:=352) (joinN (d:=344) (joinH (d:=4) (joinN (d:=340) rangeL4d0n336k11h11 rangeL4d0n341k11h11) rangeL8d5n336k11h11) rangeL8d0n345k11h11) rangeL8d0n353k11h11) (joinN (d:=352) rangeL17d9n336k11h11 rangeL17d9n353k11h11)) (joinN (d:=352) (joinH (d:=26) rangeL26d18n336k11h11 rangeL34d27n336k11h11) rangeL34d18n353k11h11))

end ShortBound.BayLightRange
end Conjectures.Erdos272
