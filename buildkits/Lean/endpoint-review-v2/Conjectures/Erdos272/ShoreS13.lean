module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.ShoalTableS0d0n300k13h13
public import Conjectures.Erdos272.ShoalTableS0d0n301k13h13
public import Conjectures.Erdos272.ShoalTableS1d0n300k13h13
public import Conjectures.Erdos272.ShoalTableS1d0n302k13h13
public import Conjectures.Erdos272.ShoalTableS2d1n300k13h13
public import Conjectures.Erdos272.ShoalTableS1d0n303k13h13
public import Conjectures.Erdos272.ShoalTableS2d1n303k13h13
public import Conjectures.Erdos272.ShoalTableS4d2n300k13h13
public import Conjectures.Erdos272.ShoalTableS1d0n305k13h13
public import Conjectures.Erdos272.ShoalTableS1d0n307k13h13
public import Conjectures.Erdos272.ShoalTableS2d1n305k13h13
public import Conjectures.Erdos272.ShoalTableS4d2n305k13h13
public import Conjectures.Erdos272.ShoalTableS8d4n300k13h13
public import Conjectures.Erdos272.ShoalTableS2d0n309k13h13
public import Conjectures.Erdos272.ShoalTableS2d0n312k13h13
public import Conjectures.Erdos272.ShoalTableS4d2n309k13h13
public import Conjectures.Erdos272.ShoalTableS4d0n314k13h13
public import Conjectures.Erdos272.ShoalTableS8d4n309k13h13
public import Conjectures.Erdos272.ShoalTableS16d8n300k13h13
public import Conjectures.Erdos272.ShoalTableS4d0n318k13h13
public import Conjectures.Erdos272.ShoalTableS4d0n323k13h13
public import Conjectures.Erdos272.ShoalTableS8d4n318k13h13
public import Conjectures.Erdos272.ShoalTableS4d0n327k13h13
public import Conjectures.Erdos272.ShoalTableS8d4n327k13h13
public import Conjectures.Erdos272.ShoalTableS16d8n318k13h13
public import Conjectures.Erdos272.ShoalTableS32d16n300k13h13
public import Conjectures.Erdos272.ShoalTableS4d0n335k13h13
public import Conjectures.Erdos272.ShoalTableS8d4n335k13h13
public import Conjectures.Erdos272.ShoalTableS8d0n344k13h13
public import Conjectures.Erdos272.ShoalTableS16d8n335k13h13
public import Conjectures.Erdos272.ShoalTableS8d0n352k13h13
public import Conjectures.Erdos272.ShoalTableS8d0n361k13h13
public import Conjectures.Erdos272.ShoalTableS16d8n352k13h13
public import Conjectures.Erdos272.ShoalTableS32d16n335k13h13
public import Conjectures.Erdos272.Reed301TableS1d0n301k13h13

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.ShoalCheck

theorem shoreS13 : Section true 32 0 300 368 13 13 :=
  (joinN (d:=334) (joinH (d:=16) (joinN (d:=317) (joinH (d:=8) (joinN (d:=308) (joinH (d:=4) (joinN (d:=304) (joinH (d:=2) (joinN (d:=302) (joinH (d:=1) (joinN (d:=301) (joinH (d:=0) (joinN (d:=300) rangeS0d0n300k13h13 rangeS0d0n301k13h13) (joinN (d:=300) rangeS1d0n300k13h13 ShortBound.Reed301Check.rangeS1d0n301k13h13)) rangeS1d0n302k13h13) rangeS2d1n300k13h13) (joinH (d:=1) rangeS1d0n303k13h13 rangeS2d1n303k13h13)) rangeS4d2n300k13h13) (joinH (d:=2) (joinH (d:=1) (joinN (d:=306) rangeS1d0n305k13h13 rangeS1d0n307k13h13) rangeS2d1n305k13h13) rangeS4d2n305k13h13)) rangeS8d4n300k13h13) (joinH (d:=4) (joinN (d:=313) (joinH (d:=2) (joinN (d:=311) rangeS2d0n309k13h13 rangeS2d0n312k13h13) rangeS4d2n309k13h13) rangeS4d0n314k13h13) rangeS8d4n309k13h13)) rangeS16d8n300k13h13) (joinH (d:=8) (joinN (d:=326) (joinH (d:=4) (joinN (d:=322) rangeS4d0n318k13h13 rangeS4d0n323k13h13) rangeS8d4n318k13h13) (joinH (d:=4) rangeS4d0n327k13h13 rangeS8d4n327k13h13)) rangeS16d8n318k13h13)) rangeS32d16n300k13h13) (joinH (d:=16) (joinN (d:=351) (joinH (d:=8) (joinN (d:=343) (joinH (d:=4) rangeS4d0n335k13h13 rangeS8d4n335k13h13) rangeS8d0n344k13h13) rangeS16d8n335k13h13) (joinH (d:=8) (joinN (d:=360) rangeS8d0n352k13h13 rangeS8d0n361k13h13) rangeS16d8n352k13h13)) rangeS32d16n335k13h13))

end ShortBound.ShoalCheck
end Conjectures.Erdos272
