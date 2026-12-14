module

public import Conjectures.Erdos272.BarCases
public import Conjectures.Erdos272.LagoonTableL5d0n300k9h9
public import Conjectures.Erdos272.LagoonTableL5d0n309k9h9
public import Conjectures.Erdos272.LagoonTableL5d0n318k9h9
public import Conjectures.Erdos272.LagoonTableL5d0n335k9h9
public import Conjectures.Erdos272.LagoonTableP5d0n300k9h9
public import Conjectures.Erdos272.LagoonTableP5d0n335k9h9
public import Conjectures.Erdos272.LagoonTableS5d0n300k9h9
public import Conjectures.Erdos272.LagoonTableS5d0n309k9h9
public import Conjectures.Erdos272.LagoonTableS5d0n318k9h9
public import Conjectures.Erdos272.LagoonTableS5d0n335k9h9
public import Conjectures.Erdos272.LagoonTableMini9v15h17n300m308
public import Conjectures.Erdos272.LagoonTableMini9v18h19n300m308
public import Conjectures.Erdos272.LagoonTableMini9v15h17n309m317
public import Conjectures.Erdos272.LagoonTableMini9v18h19n309m317
public import Conjectures.Erdos272.LagoonTableMini9v20h24n300m317
public import Conjectures.Erdos272.LagoonTableMini9v15h19n318m334
public import Conjectures.Erdos272.LagoonTableMini9v20h24n318m334
public import Conjectures.Erdos272.LagoonTableMini9v25h29n300m317
public import Conjectures.Erdos272.LagoonTableMini9v30h33n300m317
public import Conjectures.Erdos272.LagoonTableMini9v25h33n318m334
public import Conjectures.Erdos272.LagoonTableMini9v15h19n335m351
public import Conjectures.Erdos272.LagoonTableMini9v20h24n335m351
public import Conjectures.Erdos272.LagoonTableMini9v15h24n352m368
public import Conjectures.Erdos272.LagoonTableMini9v25h33n335m368
public import Conjectures.Erdos272.LagoonTableMini9v34h38n300m317
public import Conjectures.Erdos272.LagoonTableMini9v39h43n300m317
public import Conjectures.Erdos272.LagoonTableMini9v34h43n318m334
public import Conjectures.Erdos272.LagoonTableMini9v44h46n300m308
public import Conjectures.Erdos272.LagoonTableMini9v47h48n300m308
public import Conjectures.Erdos272.LagoonTableMini9v44h48n309m317
public import Conjectures.Erdos272.LagoonTableMini9v49h50n300m308
public import Conjectures.Erdos272.LagoonTableMini9v51h52n300m302
public import Conjectures.Erdos272.LagoonTableMini9v51h52n303m304
public import Conjectures.Erdos272.LagoonTableMini9v51h52n305m308
public import Conjectures.Erdos272.LagoonTableMini9v49h52n309m317
public import Conjectures.Erdos272.LagoonTableMini9v44h48n318m334
public import Conjectures.Erdos272.LagoonTableMini9v49h52n318m334
public import Conjectures.Erdos272.LagoonTableMini9v34h43n335m368
public import Conjectures.Erdos272.LagoonTableMini9v44h52n335m368

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace ShortBound.LagoonLiteCheck
theorem lagoonJoinL9r5d0 : Section 5 0 300 368 9 9 :=
  (joinN (d:=317) (joinN (d:=308) rangeL5d0n300k9h9 rangeL5d0n309k9h9) (joinN (d:=334) rangeL5d0n318k9h9 rangeL5d0n335k9h9))
end ShortBound.LagoonLiteCheck

namespace ShortBound.LagoonForceCheck
theorem lagoonJoinP9r5d0 : Section false 5 0 300 368 9 9 :=
  (joinN (d:=334) rangeP5d0n300k9h9 rangeP5d0n335k9h9)
end ShortBound.LagoonForceCheck

namespace ShortBound.LagoonCheck
theorem lagoonJoinS9r5d0 : Section true 5 0 300 368 9 9 :=
  (joinN (d:=317) (joinN (d:=308) rangeS5d0n300k9h9 rangeS5d0n309k9h9) (joinN (d:=334) rangeS5d0n318k9h9 rangeS5d0n335k9h9))
end ShortBound.LagoonCheck

theorem WorstPoint.Second.lagoonNine {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 300 ≤ n) (hM : n ≤ 368) (hk : Y.card ≤ B.card)
    (hy : Y.card = 9) (hh : B.card ≤ 52) :
    F.card ≤ szabo n := by
  by_cases hl : 15 ≤ B.card
  · by_cases B_33 : B.card ≤ 33
    · by_cases n_334 : n ≤ 334
      · by_cases B_24 : B.card ≤ 24
        · by_cases n_317 : n ≤ 317
          · by_cases B_19 : B.card ≤ 19
            · by_cases n_308 : n ≤ 308
              · by_cases B_17 : B.card ≤ 17
                · exact ShortBound.Lagoon.rangeMini9v15h17n300m308 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                exact ShortBound.Lagoon.rangeMini9v18h19n300m308 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              by_cases B_17 : B.card ≤ 17
              · exact ShortBound.Lagoon.rangeMini9v15h17n309m317 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              exact ShortBound.Lagoon.rangeMini9v18h19n309m317 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            exact ShortBound.Lagoon.rangeMini9v20h24n300m317 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          by_cases B_19 : B.card ≤ 19
          · exact ShortBound.Lagoon.rangeMini9v15h19n318m334 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          exact ShortBound.Lagoon.rangeMini9v20h24n318m334 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        by_cases n_317 : n ≤ 317
        · by_cases B_29 : B.card ≤ 29
          · exact ShortBound.Lagoon.rangeMini9v25h29n300m317 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          exact ShortBound.Lagoon.rangeMini9v30h33n300m317 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        exact ShortBound.Lagoon.rangeMini9v25h33n318m334 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      by_cases B_24 : B.card ≤ 24
      · by_cases n_351 : n ≤ 351
        · by_cases B_19 : B.card ≤ 19
          · exact ShortBound.Lagoon.rangeMini9v15h19n335m351 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          exact ShortBound.Lagoon.rangeMini9v20h24n335m351 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        exact ShortBound.Lagoon.rangeMini9v15h24n352m368 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ShortBound.Lagoon.rangeMini9v25h33n335m368 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases n_334 : n ≤ 334
    · by_cases B_43 : B.card ≤ 43
      · by_cases n_317 : n ≤ 317
        · by_cases B_38 : B.card ≤ 38
          · exact ShortBound.Lagoon.rangeMini9v34h38n300m317 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          exact ShortBound.Lagoon.rangeMini9v39h43n300m317 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        exact ShortBound.Lagoon.rangeMini9v34h43n318m334 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      by_cases n_317 : n ≤ 317
      · by_cases B_48 : B.card ≤ 48
        · by_cases n_308 : n ≤ 308
          · by_cases B_46 : B.card ≤ 46
            · exact ShortBound.Lagoon.rangeMini9v44h46n300m308 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            exact ShortBound.Lagoon.rangeMini9v47h48n300m308 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          exact ShortBound.Lagoon.rangeMini9v44h48n309m317 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        by_cases n_308 : n ≤ 308
        · by_cases B_50 : B.card ≤ 50
          · exact ShortBound.Lagoon.rangeMini9v49h50n300m308 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          by_cases n_304 : n ≤ 304
          · by_cases n_302 : n ≤ 302
            · exact ShortBound.Lagoon.rangeMini9v51h52n300m302 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            exact ShortBound.Lagoon.rangeMini9v51h52n303m304 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          exact ShortBound.Lagoon.rangeMini9v51h52n305m308 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        exact ShortBound.Lagoon.rangeMini9v49h52n309m317 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      by_cases B_48 : B.card ≤ 48
      · exact ShortBound.Lagoon.rangeMini9v44h48n318m334 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ShortBound.Lagoon.rangeMini9v49h52n318m334 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases B_43 : B.card ≤ 43
    · exact ShortBound.Lagoon.rangeMini9v34h43n335m368 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ShortBound.Lagoon.rangeMini9v44h52n335m368 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases ShortBound.Bar.divide h r (by omega) (by omega) with ⟨ha,hh₀⟩|ha
  · by_cases hd : (WorstPoint.Dawn.lower F Y.card).card ≤ Y.card
    · exact ShortBound.LagoonLiteCheck.lagoonJoinL9r5d0 h r ha (fun _ => hh₀) hd hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    have hs := lt_of_not_ge hd
    exact ShortBound.LagoonForceCheck.lagoonJoinP9r5d0 h r ha (fun _ => ShortBound.Bar.dense h (by omega) hs)
      (WorstPoint.Dawn.dense h r hk (by omega) hs) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  exact ShortBound.LagoonCheck.lagoonJoinS9r5d0 h r ha (by intro he; contradiction) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)

end Conjectures.Erdos272
