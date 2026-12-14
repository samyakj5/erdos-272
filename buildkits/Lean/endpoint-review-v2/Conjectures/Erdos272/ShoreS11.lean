module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.ShoalTableS2d0n300k11h11
public import Conjectures.Erdos272.ShoalTableS4d2n300k11h11
public import Conjectures.Erdos272.ShoalTableS4d0n305k11h11
public import Conjectures.Erdos272.ShoalTableS8d4n300k11h11
public import Conjectures.Erdos272.ShoalTableS4d0n309k11h11
public import Conjectures.Erdos272.ShoalTableS8d4n309k11h11
public import Conjectures.Erdos272.ShoalTableS17d8n300k11h11
public import Conjectures.Erdos272.ShoalTableS17d8n309k11h11
public import Conjectures.Erdos272.ShoalTableS8d0n318k11h11
public import Conjectures.Erdos272.ShoalTableS8d0n327k11h11
public import Conjectures.Erdos272.ShoalTableS17d8n318k11h11
public import Conjectures.Erdos272.ShoalTableS34d17n300k11h11
public import Conjectures.Erdos272.ShoalTableS8d0n335k11h11
public import Conjectures.Erdos272.ShoalTableS8d0n352k11h11
public import Conjectures.Erdos272.ShoalTableS17d8n335k11h11
public import Conjectures.Erdos272.ShoalTableS17d8n352k11h11
public import Conjectures.Erdos272.ShoalTableS34d17n335k11h11

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.ShoalCheck

theorem shoreS11 : Section true 34 0 300 368 11 11 :=
  (joinN (d:=334) (joinH (d:=17) (joinN (d:=317) (joinH (d:=8) (joinN (d:=308) (joinH (d:=4) (joinN (d:=304) (joinH (d:=2) rangeS2d0n300k11h11 rangeS4d2n300k11h11) rangeS4d0n305k11h11) rangeS8d4n300k11h11) (joinH (d:=4) rangeS4d0n309k11h11 rangeS8d4n309k11h11)) (joinN (d:=308) rangeS17d8n300k11h11 rangeS17d8n309k11h11)) (joinH (d:=8) (joinN (d:=326) rangeS8d0n318k11h11 rangeS8d0n327k11h11) rangeS17d8n318k11h11)) rangeS34d17n300k11h11) (joinH (d:=17) (joinH (d:=8) (joinN (d:=351) rangeS8d0n335k11h11 rangeS8d0n352k11h11) (joinN (d:=351) rangeS17d8n335k11h11 rangeS17d8n352k11h11)) rangeS34d17n335k11h11))

end ShortBound.ShoalCheck
end Conjectures.Erdos272
