module

public import Conjectures.Erdos272.ShoreJoin
public import Conjectures.Erdos272.ShoalTableS0d0n300k12h12
public import Conjectures.Erdos272.ShoalTableS1d0n300k12h12
public import Conjectures.Erdos272.ShoalTableS1d0n301k12h12
public import Conjectures.Erdos272.ShoalTableS1d0n302k12h12
public import Conjectures.Erdos272.ShoalTableS2d1n300k12h12
public import Conjectures.Erdos272.ShoalTableS2d0n303k12h12
public import Conjectures.Erdos272.ShoalTableS4d2n300k12h12
public import Conjectures.Erdos272.ShoalTableS1d0n305k12h12
public import Conjectures.Erdos272.ShoalTableS2d1n305k12h12
public import Conjectures.Erdos272.ShoalTableS4d2n305k12h12
public import Conjectures.Erdos272.ShoalTableS8d4n300k12h12
public import Conjectures.Erdos272.ShoalTableS8d4n305k12h12
public import Conjectures.Erdos272.ShoalTableS2d0n309k12h12
public import Conjectures.Erdos272.ShoalTableS4d2n309k12h12
public import Conjectures.Erdos272.ShoalTableS4d0n314k12h12
public import Conjectures.Erdos272.ShoalTableS8d4n309k12h12
public import Conjectures.Erdos272.ShoalTableS16d8n300k12h12
public import Conjectures.Erdos272.ShoalTableS16d8n309k12h12
public import Conjectures.Erdos272.ShoalTableS4d0n318k12h12
public import Conjectures.Erdos272.ShoalTableS8d4n318k12h12
public import Conjectures.Erdos272.ShoalTableS8d0n327k12h12
public import Conjectures.Erdos272.ShoalTableS16d8n318k12h12
public import Conjectures.Erdos272.ShoalTableS33d16n300k12h12
public import Conjectures.Erdos272.ShoalTableS8d0n335k12h12
public import Conjectures.Erdos272.ShoalTableS8d0n344k12h12
public import Conjectures.Erdos272.ShoalTableS16d8n335k12h12
public import Conjectures.Erdos272.ShoalTableS16d0n352k12h12
public import Conjectures.Erdos272.ShoalTableS33d16n335k12h12

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

namespace ShortBound.ShoalCheck

theorem shoreS12 : Section true 33 0 300 368 12 12 :=
  (joinN (d:=334) (joinH (d:=16) (joinN (d:=317) (joinH (d:=8) (joinN (d:=308) (joinH (d:=4) (joinN (d:=304) (joinH (d:=2) (joinN (d:=302) (joinH (d:=1) (joinN (d:=301) (joinH (d:=0) rangeS0d0n300k12h12 (joinN (d:=300) rangeS1d0n300k12h12 rangeS1d0n301k12h12)) rangeS1d0n302k12h12) rangeS2d1n300k12h12) rangeS2d0n303k12h12) rangeS4d2n300k12h12) (joinH (d:=2) (joinH (d:=1) rangeS1d0n305k12h12 rangeS2d1n305k12h12) rangeS4d2n305k12h12)) (joinN (d:=304) rangeS8d4n300k12h12 rangeS8d4n305k12h12)) (joinH (d:=4) (joinN (d:=313) (joinH (d:=2) rangeS2d0n309k12h12 rangeS4d2n309k12h12) rangeS4d0n314k12h12) rangeS8d4n309k12h12)) (joinN (d:=308) rangeS16d8n300k12h12 rangeS16d8n309k12h12)) (joinH (d:=8) (joinN (d:=326) (joinH (d:=4) rangeS4d0n318k12h12 rangeS8d4n318k12h12) rangeS8d0n327k12h12) rangeS16d8n318k12h12)) rangeS33d16n300k12h12) (joinH (d:=16) (joinN (d:=351) (joinH (d:=8) (joinN (d:=343) rangeS8d0n335k12h12 rangeS8d0n344k12h12) rangeS16d8n335k12h12) rangeS16d0n352k12h12) rangeS33d16n335k12h12))

end ShortBound.ShoalCheck
end Conjectures.Erdos272
