module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.ShoalTableS0d0n300k10h10
public import Conjectures.Erdos272.ShoalTableS1d0n300k10h10
public import Conjectures.Erdos272.ShoalTableS1d0n302k10h10
public import Conjectures.Erdos272.ShoalTableS2d1n300k10h10
public import Conjectures.Erdos272.ShoalTableS2d1n302k10h10
public import Conjectures.Erdos272.ShoalTableS2d0n303k10h10
public import Conjectures.Erdos272.ShoalTableS4d2n300k10h10
public import Conjectures.Erdos272.ShoalTableS4d2n303k10h10
public import Conjectures.Erdos272.ShoalTableS1d0n305k10h10
public import Conjectures.Erdos272.ShoalTableS2d1n305k10h10
public import Conjectures.Erdos272.ShoalTableS4d2n305k10h10
public import Conjectures.Erdos272.ShoalTableS8d4n300k10h10
public import Conjectures.Erdos272.ShoalTableS2d0n309k10h10
public import Conjectures.Erdos272.ShoalTableS4d2n309k10h10
public import Conjectures.Erdos272.ShoalTableS4d0n314k10h10
public import Conjectures.Erdos272.ShoalTableS8d4n309k10h10
public import Conjectures.Erdos272.ShoalTableS17d8n300k10h10
public import Conjectures.Erdos272.ShoalTableS17d8n309k10h10
public import Conjectures.Erdos272.ShoalTableS8d0n318k10h10
public import Conjectures.Erdos272.ShoalTableS8d0n327k10h10
public import Conjectures.Erdos272.ShoalTableS17d8n318k10h10
public import Conjectures.Erdos272.ShoalTableS8d0n335k10h10
public import Conjectures.Erdos272.ShoalTableS17d8n335k10h10
public import Conjectures.Erdos272.ShoalTableS26d17n300k10h10
public import Conjectures.Erdos272.ShoalTableS26d17n309k10h10
public import Conjectures.Erdos272.ShoalTableS35d26n300k10h10
public import Conjectures.Erdos272.ShoalTableS26d17n318k10h10
public import Conjectures.Erdos272.ShoalTableS35d26n318k10h10
public import Conjectures.Erdos272.ShoalTableS26d17n335k10h10
public import Conjectures.Erdos272.ShoalTableS26d17n352k10h10
public import Conjectures.Erdos272.ShoalTableS35d26n335k10h10
public import Conjectures.Erdos272.Reed301TableS1d0n301k10h10

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.ShoalCheck

theorem shoreS10 : Section true 35 0 300 368 10 10 :=
  (joinH (d:=17) (joinN (d:=334) (joinN (d:=317) (joinH (d:=8) (joinN (d:=308) (joinH (d:=4) (joinN (d:=304) (joinH (d:=2) (joinN (d:=302) (joinH (d:=1) (joinN (d:=301) (joinH (d:=0) rangeS0d0n300k10h10 (joinN (d:=300) rangeS1d0n300k10h10 ShortBound.Reed301Check.rangeS1d0n301k10h10)) rangeS1d0n302k10h10) (joinN (d:=301) rangeS2d1n300k10h10 rangeS2d1n302k10h10)) rangeS2d0n303k10h10) (joinN (d:=302) rangeS4d2n300k10h10 rangeS4d2n303k10h10)) (joinH (d:=2) (joinH (d:=1) rangeS1d0n305k10h10 rangeS2d1n305k10h10) rangeS4d2n305k10h10)) rangeS8d4n300k10h10) (joinH (d:=4) (joinN (d:=313) (joinH (d:=2) rangeS2d0n309k10h10 rangeS4d2n309k10h10) rangeS4d0n314k10h10) rangeS8d4n309k10h10)) (joinN (d:=308) rangeS17d8n300k10h10 rangeS17d8n309k10h10)) (joinH (d:=8) (joinN (d:=326) rangeS8d0n318k10h10 rangeS8d0n327k10h10) rangeS17d8n318k10h10)) (joinH (d:=8) rangeS8d0n335k10h10 rangeS17d8n335k10h10)) (joinN (d:=334) (joinN (d:=317) (joinH (d:=26) (joinN (d:=308) rangeS26d17n300k10h10 rangeS26d17n309k10h10) rangeS35d26n300k10h10) (joinH (d:=26) rangeS26d17n318k10h10 rangeS35d26n318k10h10)) (joinH (d:=26) (joinN (d:=351) rangeS26d17n335k10h10 rangeS26d17n352k10h10) rangeS35d26n335k10h10)))

end ShortBound.ShoalCheck
end Conjectures.Erdos272
