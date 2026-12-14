module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1200 through 1286 with witness sizes from 2 to 77. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policySolo1200k2 : Mid.Policy := ⟨1200, 1286, 7, 5, 14478, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSolo1200k2_2 : Covers policySolo1200k2 2 15 := by
  refine ⟨[(0,1,1)],?_⟩
  decide +kernel

theorem cSolo1200k2_16 : Covers policySolo1200k2 16 18 := by
  refine ⟨[(32334,1,1),
    (8681,2,1),
    (0,2,1)],?_⟩
  decide +kernel

theorem cSolo1200k2_19 : Covers policySolo1200k2 19 21 := by
  refine ⟨[(74834,1,1),
    (39654,2,1),
    (28181,2,1),
    (13868,3,1),
    (2685,3,1),
    (0,2,0)],?_⟩
  decide +kernel

theorem cSolo1200k2_22 : Covers policySolo1200k2 22 22 := by
  refine ⟨[(98168,1,1),
    (51694,2,1),
    (26335,3,1),
    (14869,3,1),
    (363,4,1),
    (0,1,1)],?_⟩
  decide +kernel

theorem cSolo1200k2_23 : Covers policySolo1200k2 23 23 := by
  refine ⟨[(123167,1,1),
    (73624,2,1),
    (57410,2,1),
    (35518,3,1),
    (20409,4,1),
    (10117,4,1),
    (1573,4,1),
    (0,1,1)],?_⟩
  decide +kernel

private theorem partSolo1200k2_24_0 : entry policySolo1200k2 24 25 254000 150668 1 1 = true := by decide +kernel

private theorem partSolo1200k2_24_1 : entry policySolo1200k2 24 25 150668 92625 2 1 = true := by decide +kernel

private theorem partSolo1200k2_24_2 : entry policySolo1200k2 24 25 92625 56233 3 1 = true := by decide +kernel

private theorem partSolo1200k2_24_3 : entry policySolo1200k2 24 25 56233 43758 3 1 = true := by decide +kernel

private theorem partSolo1200k2_24_4 : entry policySolo1200k2 24 25 43758 30950 4 1 = true := by decide +kernel

private theorem partSolo1200k2_24_5 : entry policySolo1200k2 24 25 30950 24307 4 1 = true := by decide +kernel

private theorem partSolo1200k2_24_6 : entry policySolo1200k2 24 25 24307 17210 5 1 = true := by decide +kernel

private theorem partSolo1200k2_24_7 : entry policySolo1200k2 24 25 17210 11361 5 1 = true := by decide +kernel

private theorem partSolo1200k2_24_8 : entry policySolo1200k2 24 25 11361 5574 5 1 = true := by decide +kernel

private theorem partSolo1200k2_24_9 : entry policySolo1200k2 24 25 5574 258 2 0 = true := by decide +kernel

private theorem partSolo1200k2_24_10 : entry policySolo1200k2 24 25 258 0 1 1 = true := by decide +kernel

theorem cSolo1200k2_24 : Covers policySolo1200k2 24 25 :=
  ChainAt.cons partSolo1200k2_24_0 (ChainAt.cons partSolo1200k2_24_1 (ChainAt.cons partSolo1200k2_24_2 (ChainAt.cons partSolo1200k2_24_3 (ChainAt.cons partSolo1200k2_24_4 (ChainAt.cons partSolo1200k2_24_5 (ChainAt.cons partSolo1200k2_24_6 (ChainAt.cons partSolo1200k2_24_7 (ChainAt.cons partSolo1200k2_24_8 (ChainAt.cons partSolo1200k2_24_9 (ChainAt.endAt partSolo1200k2_24_10))))))))))

private theorem partSolo1200k2_26_0 : entry policySolo1200k2 26 26 254000 179001 1 1 = true := by decide +kernel

private theorem partSolo1200k2_26_1 : entry policySolo1200k2 26 26 179001 105341 2 1 = true := by decide +kernel

private theorem partSolo1200k2_26_2 : entry policySolo1200k2 26 26 105341 65717 3 1 = true := by decide +kernel

private theorem partSolo1200k2_26_3 : entry policySolo1200k2 26 26 65717 44136 4 1 = true := by decide +kernel

private theorem partSolo1200k2_26_4 : entry policySolo1200k2 26 26 44136 35023 4 1 = true := by decide +kernel

private theorem partSolo1200k2_26_5 : entry policySolo1200k2 26 26 35023 26782 5 1 = true := by decide +kernel

private theorem partSolo1200k2_26_6 : entry policySolo1200k2 26 26 26782 21341 5 1 = true := by decide +kernel

private theorem partSolo1200k2_26_7 : entry policySolo1200k2 26 26 21341 17069 5 1 = true := by decide +kernel

private theorem partSolo1200k2_26_8 : entry policySolo1200k2 26 26 17069 13844 5 1 = true := by decide +kernel

private theorem partSolo1200k2_26_9 : entry policySolo1200k2 26 26 13844 7429 4 0 = true := by decide +kernel

private theorem partSolo1200k2_26_10 : entry policySolo1200k2 26 26 7429 3276 2 0 = true := by decide +kernel

private theorem partSolo1200k2_26_11 : entry policySolo1200k2 26 26 3276 0 2 0 = true := by decide +kernel

theorem cSolo1200k2_26 : Covers policySolo1200k2 26 26 :=
  ChainAt.cons partSolo1200k2_26_0 (ChainAt.cons partSolo1200k2_26_1 (ChainAt.cons partSolo1200k2_26_2 (ChainAt.cons partSolo1200k2_26_3 (ChainAt.cons partSolo1200k2_26_4 (ChainAt.cons partSolo1200k2_26_5 (ChainAt.cons partSolo1200k2_26_6 (ChainAt.cons partSolo1200k2_26_7 (ChainAt.cons partSolo1200k2_26_8 (ChainAt.cons partSolo1200k2_26_9 (ChainAt.cons partSolo1200k2_26_10 (ChainAt.endAt partSolo1200k2_26_11)))))))))))

private theorem partSolo1200k2_27_0 : entry policySolo1200k2 27 27 254000 209000 1 1 = true := by decide +kernel

private theorem partSolo1200k2_27_1 : entry policySolo1200k2 27 27 209000 120618 2 1 = true := by decide +kernel

private theorem partSolo1200k2_27_2 : entry policySolo1200k2 27 27 120618 84335 3 1 = true := by decide +kernel

private theorem partSolo1200k2_27_3 : entry policySolo1200k2 27 27 84335 57263 4 1 = true := by decide +kernel

private theorem partSolo1200k2_27_4 : entry policySolo1200k2 27 27 57263 42703 5 1 = true := by decide +kernel

private theorem partSolo1200k2_27_5 : entry policySolo1200k2 27 27 42703 35699 5 1 = true := by decide +kernel

private theorem partSolo1200k2_27_6 : entry policySolo1200k2 27 27 35699 31818 5 1 = true := by decide +kernel

private theorem partSolo1200k2_27_7 : entry policySolo1200k2 27 27 31818 29615 5 1 = true := by decide +kernel

private theorem partSolo1200k2_27_8 : entry policySolo1200k2 27 27 29615 27162 6 1 = true := by decide +kernel

private theorem partSolo1200k2_27_9 : entry policySolo1200k2 27 27 27162 25518 6 1 = true := by decide +kernel

private theorem partSolo1200k2_27_10 : entry policySolo1200k2 27 27 25518 24319 6 1 = true := by decide +kernel

private theorem partSolo1200k2_27_11 : entry policySolo1200k2 27 27 24319 23350 6 1 = true := by decide +kernel

private theorem partSolo1200k2_27_12 : entry policySolo1200k2 27 27 23350 22503 6 1 = true := by decide +kernel

private theorem partSolo1200k2_27_13 : entry policySolo1200k2 27 27 22503 21164 5 0 = true := by decide +kernel

private theorem partSolo1200k2_27_14 : entry policySolo1200k2 27 27 21164 18946 5 0 = true := by decide +kernel

private theorem partSolo1200k2_27_15 : entry policySolo1200k2 27 27 18946 15872 4 0 = true := by decide +kernel

private theorem partSolo1200k2_27_16 : entry policySolo1200k2 27 27 15872 9550 4 0 = true := by decide +kernel

private theorem partSolo1200k2_27_17 : entry policySolo1200k2 27 27 9550 0 3 0 = true := by decide +kernel

theorem cSolo1200k2_27 : Covers policySolo1200k2 27 27 :=
  ChainAt.cons partSolo1200k2_27_0 (ChainAt.cons partSolo1200k2_27_1 (ChainAt.cons partSolo1200k2_27_2 (ChainAt.cons partSolo1200k2_27_3 (ChainAt.cons partSolo1200k2_27_4 (ChainAt.cons partSolo1200k2_27_5 (ChainAt.cons partSolo1200k2_27_6 (ChainAt.cons partSolo1200k2_27_7 (ChainAt.cons partSolo1200k2_27_8 (ChainAt.cons partSolo1200k2_27_9 (ChainAt.cons partSolo1200k2_27_10 (ChainAt.cons partSolo1200k2_27_11 (ChainAt.cons partSolo1200k2_27_12 (ChainAt.cons partSolo1200k2_27_13 (ChainAt.cons partSolo1200k2_27_14 (ChainAt.cons partSolo1200k2_27_15 (ChainAt.cons partSolo1200k2_27_16 (ChainAt.endAt partSolo1200k2_27_17)))))))))))))))))

private theorem partSolo1200k2_28_0 : entry policySolo1200k2 28 28 254000 209834 1 1 = true := by decide +kernel

private theorem partSolo1200k2_28_1 : entry policySolo1200k2 28 28 209834 119015 2 1 = true := by decide +kernel

private theorem partSolo1200k2_28_2 : entry policySolo1200k2 28 28 119015 80563 3 1 = true := by decide +kernel

private theorem partSolo1200k2_28_3 : entry policySolo1200k2 28 28 80563 54635 4 1 = true := by decide +kernel

private theorem partSolo1200k2_28_4 : entry policySolo1200k2 28 28 54635 40170 5 1 = true := by decide +kernel

private theorem partSolo1200k2_28_5 : entry policySolo1200k2 28 28 40170 33393 5 1 = true := by decide +kernel

private theorem partSolo1200k2_28_6 : entry policySolo1200k2 28 28 33393 28398 6 1 = true := by decide +kernel

private theorem partSolo1200k2_28_7 : entry policySolo1200k2 28 28 28398 25073 6 1 = true := by decide +kernel

private theorem partSolo1200k2_28_8 : entry policySolo1200k2 28 28 25073 22577 5 0 = true := by decide +kernel

private theorem partSolo1200k2_28_9 : entry policySolo1200k2 28 28 22577 18386 5 0 = true := by decide +kernel

private theorem partSolo1200k2_28_10 : entry policySolo1200k2 28 28 18386 12406 4 0 = true := by decide +kernel

private theorem partSolo1200k2_28_11 : entry policySolo1200k2 28 28 12406 4027 3 0 = true := by decide +kernel

private theorem partSolo1200k2_28_12 : entry policySolo1200k2 28 28 4027 0 2 0 = true := by decide +kernel

theorem cSolo1200k2_28 : Covers policySolo1200k2 28 28 :=
  ChainAt.cons partSolo1200k2_28_0 (ChainAt.cons partSolo1200k2_28_1 (ChainAt.cons partSolo1200k2_28_2 (ChainAt.cons partSolo1200k2_28_3 (ChainAt.cons partSolo1200k2_28_4 (ChainAt.cons partSolo1200k2_28_5 (ChainAt.cons partSolo1200k2_28_6 (ChainAt.cons partSolo1200k2_28_7 (ChainAt.cons partSolo1200k2_28_8 (ChainAt.cons partSolo1200k2_28_9 (ChainAt.cons partSolo1200k2_28_10 (ChainAt.cons partSolo1200k2_28_11 (ChainAt.endAt partSolo1200k2_28_12))))))))))))

private theorem partSolo1200k2_29_0 : entry policySolo1200k2 29 29 254000 241501 1 1 = true := by decide +kernel

private theorem partSolo1200k2_29_1 : entry policySolo1200k2 29 29 241501 133697 2 1 = true := by decide +kernel

private theorem partSolo1200k2_29_2 : entry policySolo1200k2 29 29 133697 98921 3 1 = true := by decide +kernel

private theorem partSolo1200k2_29_3 : entry policySolo1200k2 29 29 98921 67635 4 1 = true := by decide +kernel

private theorem partSolo1200k2_29_4 : entry policySolo1200k2 29 29 67635 51037 5 1 = true := by decide +kernel

private theorem partSolo1200k2_29_5 : entry policySolo1200k2 29 29 51037 43837 5 1 = true := by decide +kernel

private theorem partSolo1200k2_29_6 : entry policySolo1200k2 29 29 43837 38782 6 1 = true := by decide +kernel

private theorem partSolo1200k2_29_7 : entry policySolo1200k2 29 29 38782 35934 6 1 = true := by decide +kernel

private theorem partSolo1200k2_29_8 : entry policySolo1200k2 29 29 35934 34403 6 1 = true := by decide +kernel

private theorem partSolo1200k2_29_9 : entry policySolo1200k2 29 29 34403 33344 6 1 = true := by decide +kernel

private theorem partSolo1200k2_29_10 : entry policySolo1200k2 29 29 33344 32606 5 0 = true := by decide +kernel

private theorem partSolo1200k2_29_11 : entry policySolo1200k2 29 29 32606 31404 5 0 = true := by decide +kernel

private theorem partSolo1200k2_29_12 : entry policySolo1200k2 29 29 31404 29748 5 0 = true := by decide +kernel

private theorem partSolo1200k2_29_13 : entry policySolo1200k2 29 29 29748 27150 5 0 = true := by decide +kernel

private theorem partSolo1200k2_29_14 : entry policySolo1200k2 29 29 27150 22896 5 0 = true := by decide +kernel

private theorem partSolo1200k2_29_15 : entry policySolo1200k2 29 29 22896 16343 5 0 = true := by decide +kernel

private theorem partSolo1200k2_29_16 : entry policySolo1200k2 29 29 16343 5840 4 0 = true := by decide +kernel

private theorem partSolo1200k2_29_17 : entry policySolo1200k2 29 29 5840 0 2 0 = true := by decide +kernel

theorem cSolo1200k2_29 : Covers policySolo1200k2 29 29 :=
  ChainAt.cons partSolo1200k2_29_0 (ChainAt.cons partSolo1200k2_29_1 (ChainAt.cons partSolo1200k2_29_2 (ChainAt.cons partSolo1200k2_29_3 (ChainAt.cons partSolo1200k2_29_4 (ChainAt.cons partSolo1200k2_29_5 (ChainAt.cons partSolo1200k2_29_6 (ChainAt.cons partSolo1200k2_29_7 (ChainAt.cons partSolo1200k2_29_8 (ChainAt.cons partSolo1200k2_29_9 (ChainAt.cons partSolo1200k2_29_10 (ChainAt.cons partSolo1200k2_29_11 (ChainAt.cons partSolo1200k2_29_12 (ChainAt.cons partSolo1200k2_29_13 (ChainAt.cons partSolo1200k2_29_14 (ChainAt.cons partSolo1200k2_29_15 (ChainAt.cons partSolo1200k2_29_16 (ChainAt.endAt partSolo1200k2_29_17)))))))))))))))))

private theorem partSolo1200k2_30_0 : entry policySolo1200k2 30 30 254000 148837 2 1 = true := by decide +kernel

private theorem partSolo1200k2_30_1 : entry policySolo1200k2 30 30 148837 109506 3 1 = true := by decide +kernel

private theorem partSolo1200k2_30_2 : entry policySolo1200k2 30 30 109506 77944 4 1 = true := by decide +kernel

private theorem partSolo1200k2_30_3 : entry policySolo1200k2 30 30 77944 60365 5 1 = true := by decide +kernel

private theorem partSolo1200k2_30_4 : entry policySolo1200k2 30 30 60365 51092 6 1 = true := by decide +kernel

private theorem partSolo1200k2_30_5 : entry policySolo1200k2 30 30 51092 46890 6 1 = true := by decide +kernel

private theorem partSolo1200k2_30_6 : entry policySolo1200k2 30 30 46890 44852 6 1 = true := by decide +kernel

private theorem partSolo1200k2_30_7 : entry policySolo1200k2 30 30 44852 43812 6 1 = true := by decide +kernel

private theorem partSolo1200k2_30_8 : entry policySolo1200k2 30 30 43812 43191 6 1 = true := by decide +kernel

private theorem partSolo1200k2_30_9 : entry policySolo1200k2 30 30 43191 42552 6 0 = true := by decide +kernel

private theorem partSolo1200k2_30_10 : entry policySolo1200k2 30 30 42552 41755 6 0 = true := by decide +kernel

private theorem partSolo1200k2_30_11 : entry policySolo1200k2 30 30 41755 40822 5 0 = true := by decide +kernel

private theorem partSolo1200k2_30_12 : entry policySolo1200k2 30 30 40822 39643 5 0 = true := by decide +kernel

private theorem partSolo1200k2_30_13 : entry policySolo1200k2 30 30 39643 38189 5 0 = true := by decide +kernel

private theorem partSolo1200k2_30_14 : entry policySolo1200k2 30 30 38189 36109 5 0 = true := by decide +kernel

private theorem partSolo1200k2_30_15 : entry policySolo1200k2 30 30 36109 33445 5 0 = true := by decide +kernel

private theorem partSolo1200k2_30_16 : entry policySolo1200k2 30 30 33445 29560 5 0 = true := by decide +kernel

private theorem partSolo1200k2_30_17 : entry policySolo1200k2 30 30 29560 24166 5 0 = true := by decide +kernel

private theorem partSolo1200k2_30_18 : entry policySolo1200k2 30 30 24166 17960 4 0 = true := by decide +kernel

private theorem partSolo1200k2_30_19 : entry policySolo1200k2 30 30 17960 7210 4 0 = true := by decide +kernel

private theorem partSolo1200k2_30_20 : entry policySolo1200k2 30 30 7210 0 2 0 = true := by decide +kernel

theorem cSolo1200k2_30 : Covers policySolo1200k2 30 30 :=
  ChainAt.cons partSolo1200k2_30_0 (ChainAt.cons partSolo1200k2_30_1 (ChainAt.cons partSolo1200k2_30_2 (ChainAt.cons partSolo1200k2_30_3 (ChainAt.cons partSolo1200k2_30_4 (ChainAt.cons partSolo1200k2_30_5 (ChainAt.cons partSolo1200k2_30_6 (ChainAt.cons partSolo1200k2_30_7 (ChainAt.cons partSolo1200k2_30_8 (ChainAt.cons partSolo1200k2_30_9 (ChainAt.cons partSolo1200k2_30_10 (ChainAt.cons partSolo1200k2_30_11 (ChainAt.cons partSolo1200k2_30_12 (ChainAt.cons partSolo1200k2_30_13 (ChainAt.cons partSolo1200k2_30_14 (ChainAt.cons partSolo1200k2_30_15 (ChainAt.cons partSolo1200k2_30_16 (ChainAt.cons partSolo1200k2_30_17 (ChainAt.cons partSolo1200k2_30_18 (ChainAt.cons partSolo1200k2_30_19 (ChainAt.endAt partSolo1200k2_30_20))))))))))))))))))))

private theorem partSolo1200k2_31_0 : entry policySolo1200k2 31 32 254000 166673 2 1 = true := by decide +kernel

private theorem partSolo1200k2_31_1 : entry policySolo1200k2 31 32 166673 122301 3 1 = true := by decide +kernel

private theorem partSolo1200k2_31_2 : entry policySolo1200k2 31 32 122301 94724 4 1 = true := by decide +kernel

private theorem partSolo1200k2_31_3 : entry policySolo1200k2 31 32 94724 73352 5 1 = true := by decide +kernel

private theorem partSolo1200k2_31_4 : entry policySolo1200k2 31 32 73352 62457 6 1 = true := by decide +kernel

private theorem partSolo1200k2_31_5 : entry policySolo1200k2 31 32 62457 57689 6 1 = true := by decide +kernel

private theorem partSolo1200k2_31_6 : entry policySolo1200k2 31 32 57689 55046 7 1 = true := by decide +kernel

private theorem partSolo1200k2_31_7 : entry policySolo1200k2 31 32 55046 53533 6 0 = true := by decide +kernel

private theorem partSolo1200k2_31_8 : entry policySolo1200k2 31 32 53533 51946 6 0 = true := by decide +kernel

private theorem partSolo1200k2_31_9 : entry policySolo1200k2 31 32 51946 50094 6 0 = true := by decide +kernel

private theorem partSolo1200k2_31_10 : entry policySolo1200k2 31 32 50094 47987 6 0 = true := by decide +kernel

private theorem partSolo1200k2_31_11 : entry policySolo1200k2 31 32 47987 45614 6 0 = true := by decide +kernel

private theorem partSolo1200k2_31_12 : entry policySolo1200k2 31 32 45614 43496 5 0 = true := by decide +kernel

private theorem partSolo1200k2_31_13 : entry policySolo1200k2 31 32 43496 40787 5 0 = true := by decide +kernel

private theorem partSolo1200k2_31_14 : entry policySolo1200k2 31 32 40787 37316 5 0 = true := by decide +kernel

private theorem partSolo1200k2_31_15 : entry policySolo1200k2 31 32 37316 32823 5 0 = true := by decide +kernel

private theorem partSolo1200k2_31_16 : entry policySolo1200k2 31 32 32823 26814 5 0 = true := by decide +kernel

private theorem partSolo1200k2_31_17 : entry policySolo1200k2 31 32 26814 18157 5 0 = true := by decide +kernel

private theorem partSolo1200k2_31_18 : entry policySolo1200k2 31 32 18157 6297 4 0 = true := by decide +kernel

private theorem partSolo1200k2_31_19 : entry policySolo1200k2 31 32 6297 0 2 0 = true := by decide +kernel

theorem cSolo1200k2_31 : Covers policySolo1200k2 31 32 :=
  ChainAt.cons partSolo1200k2_31_0 (ChainAt.cons partSolo1200k2_31_1 (ChainAt.cons partSolo1200k2_31_2 (ChainAt.cons partSolo1200k2_31_3 (ChainAt.cons partSolo1200k2_31_4 (ChainAt.cons partSolo1200k2_31_5 (ChainAt.cons partSolo1200k2_31_6 (ChainAt.cons partSolo1200k2_31_7 (ChainAt.cons partSolo1200k2_31_8 (ChainAt.cons partSolo1200k2_31_9 (ChainAt.cons partSolo1200k2_31_10 (ChainAt.cons partSolo1200k2_31_11 (ChainAt.cons partSolo1200k2_31_12 (ChainAt.cons partSolo1200k2_31_13 (ChainAt.cons partSolo1200k2_31_14 (ChainAt.cons partSolo1200k2_31_15 (ChainAt.cons partSolo1200k2_31_16 (ChainAt.cons partSolo1200k2_31_17 (ChainAt.cons partSolo1200k2_31_18 (ChainAt.endAt partSolo1200k2_31_19)))))))))))))))))))

private theorem partSolo1200k2_33_0 : entry policySolo1200k2 33 36 254000 163749 3 1 = true := by decide +kernel

private theorem partSolo1200k2_33_1 : entry policySolo1200k2 33 36 163749 120710 5 1 = true := by decide +kernel

private theorem partSolo1200k2_33_2 : entry policySolo1200k2 33 36 120710 102990 6 1 = true := by decide +kernel

private theorem partSolo1200k2_33_3 : entry policySolo1200k2 33 36 102990 92614 6 1 = true := by decide +kernel

private theorem partSolo1200k2_33_4 : entry policySolo1200k2 33 36 92614 84500 6 0 = true := by decide +kernel

private theorem partSolo1200k2_33_5 : entry policySolo1200k2 33 36 84500 76974 6 0 = true := by decide +kernel

private theorem partSolo1200k2_33_6 : entry policySolo1200k2 33 36 76974 69987 6 0 = true := by decide +kernel

private theorem partSolo1200k2_33_7 : entry policySolo1200k2 33 36 69987 63273 6 0 = true := by decide +kernel

private theorem partSolo1200k2_33_8 : entry policySolo1200k2 33 36 63273 56713 6 0 = true := by decide +kernel

private theorem partSolo1200k2_33_9 : entry policySolo1200k2 33 36 56713 51507 5 0 = true := by decide +kernel

private theorem partSolo1200k2_33_10 : entry policySolo1200k2 33 36 51507 45884 5 0 = true := by decide +kernel

private theorem partSolo1200k2_33_11 : entry policySolo1200k2 33 36 45884 39547 5 0 = true := by decide +kernel

private theorem partSolo1200k2_33_12 : entry policySolo1200k2 33 36 39547 32090 5 0 = true := by decide +kernel

private theorem partSolo1200k2_33_13 : entry policySolo1200k2 33 36 32090 22806 5 0 = true := by decide +kernel

private theorem partSolo1200k2_33_14 : entry policySolo1200k2 33 36 22806 12710 4 0 = true := by decide +kernel

private theorem partSolo1200k2_33_15 : entry policySolo1200k2 33 36 12710 220 3 0 = true := by decide +kernel

private theorem partSolo1200k2_33_16 : entry policySolo1200k2 33 36 220 0 1 1 = true := by decide +kernel

theorem cSolo1200k2_33 : Covers policySolo1200k2 33 36 :=
  ChainAt.cons partSolo1200k2_33_0 (ChainAt.cons partSolo1200k2_33_1 (ChainAt.cons partSolo1200k2_33_2 (ChainAt.cons partSolo1200k2_33_3 (ChainAt.cons partSolo1200k2_33_4 (ChainAt.cons partSolo1200k2_33_5 (ChainAt.cons partSolo1200k2_33_6 (ChainAt.cons partSolo1200k2_33_7 (ChainAt.cons partSolo1200k2_33_8 (ChainAt.cons partSolo1200k2_33_9 (ChainAt.cons partSolo1200k2_33_10 (ChainAt.cons partSolo1200k2_33_11 (ChainAt.cons partSolo1200k2_33_12 (ChainAt.cons partSolo1200k2_33_13 (ChainAt.cons partSolo1200k2_33_14 (ChainAt.cons partSolo1200k2_33_15 (ChainAt.endAt partSolo1200k2_33_16))))))))))))))))

private theorem partSolo1200k2_37_0 : entry policySolo1200k2 37 43 254000 165578 4 0 = true := by decide +kernel

private theorem partSolo1200k2_37_1 : entry policySolo1200k2 37 43 165578 136961 5 0 = true := by decide +kernel

private theorem partSolo1200k2_37_2 : entry policySolo1200k2 37 43 136961 114325 6 0 = true := by decide +kernel

private theorem partSolo1200k2_37_3 : entry policySolo1200k2 37 43 114325 95629 5 0 = true := by decide +kernel

private theorem partSolo1200k2_37_4 : entry policySolo1200k2 37 43 95629 78105 5 0 = true := by decide +kernel

private theorem partSolo1200k2_37_5 : entry policySolo1200k2 37 43 78105 63059 5 0 = true := by decide +kernel

private theorem partSolo1200k2_37_6 : entry policySolo1200k2 37 43 63059 49763 5 0 = true := by decide +kernel

private theorem partSolo1200k2_37_7 : entry policySolo1200k2 37 43 49763 37191 5 0 = true := by decide +kernel

private theorem partSolo1200k2_37_8 : entry policySolo1200k2 37 43 37191 27785 4 0 = true := by decide +kernel

private theorem partSolo1200k2_37_9 : entry policySolo1200k2 37 43 27785 16370 4 0 = true := by decide +kernel

private theorem partSolo1200k2_37_10 : entry policySolo1200k2 37 43 16370 5574 3 0 = true := by decide +kernel

private theorem partSolo1200k2_37_11 : entry policySolo1200k2 37 43 5574 0 2 0 = true := by decide +kernel

theorem cSolo1200k2_37 : Covers policySolo1200k2 37 43 :=
  ChainAt.cons partSolo1200k2_37_0 (ChainAt.cons partSolo1200k2_37_1 (ChainAt.cons partSolo1200k2_37_2 (ChainAt.cons partSolo1200k2_37_3 (ChainAt.cons partSolo1200k2_37_4 (ChainAt.cons partSolo1200k2_37_5 (ChainAt.cons partSolo1200k2_37_6 (ChainAt.cons partSolo1200k2_37_7 (ChainAt.cons partSolo1200k2_37_8 (ChainAt.cons partSolo1200k2_37_9 (ChainAt.cons partSolo1200k2_37_10 (ChainAt.endAt partSolo1200k2_37_11)))))))))))

theorem cSolo1200k2_44 : Covers policySolo1200k2 44 51 := by
  refine ⟨[(161547,3,0),
    (121156,4,0),
    (91972,4,0),
    (66518,4,0),
    (46507,4,0),
    (29533,4,0),
    (13618,4,0),
    (0,3,0)],?_⟩
  decide +kernel

theorem cSolo1200k2_52 : Covers policySolo1200k2 52 60 := by
  refine ⟨[(183242,2,0),
    (132581,3,0),
    (87552,4,0),
    (53097,4,0),
    (30055,4,0),
    (17034,3,0),
    (3150,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem cSolo1200k2_61 : Covers policySolo1200k2 61 71 := by
  refine ⟨[(159057,2,0),
    (104971,3,0),
    (69576,3,0),
    (47175,3,0),
    (31867,3,0),
    (19875,3,0),
    (9090,3,0),
    (3789,2,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem cSolo1200k2_72 : Covers policySolo1200k2 72 77 := by
  refine ⟨[(131413,2,0),
    (98056,2,0),
    (51960,3,0),
    (26875,3,0),
    (10551,3,0),
    (1898,2,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableSolo1200k2 : Table policySolo1200k2 2 77 := by
  intro h hh hm
  by_cases h2 : h ≤ 15
  · exact ⟨_,_,by omega,h2,cSolo1200k2_2⟩
  by_cases h16 : h ≤ 18
  · exact ⟨_,_,by omega,h16,cSolo1200k2_16⟩
  by_cases h19 : h ≤ 21
  · exact ⟨_,_,by omega,h19,cSolo1200k2_19⟩
  by_cases h22 : h ≤ 22
  · exact ⟨_,_,by omega,h22,cSolo1200k2_22⟩
  by_cases h23 : h ≤ 23
  · exact ⟨_,_,by omega,h23,cSolo1200k2_23⟩
  by_cases h24 : h ≤ 25
  · exact ⟨_,_,by omega,h24,cSolo1200k2_24⟩
  by_cases h26 : h ≤ 26
  · exact ⟨_,_,by omega,h26,cSolo1200k2_26⟩
  by_cases h27 : h ≤ 27
  · exact ⟨_,_,by omega,h27,cSolo1200k2_27⟩
  by_cases h28 : h ≤ 28
  · exact ⟨_,_,by omega,h28,cSolo1200k2_28⟩
  by_cases h29 : h ≤ 29
  · exact ⟨_,_,by omega,h29,cSolo1200k2_29⟩
  by_cases h30 : h ≤ 30
  · exact ⟨_,_,by omega,h30,cSolo1200k2_30⟩
  by_cases h31 : h ≤ 32
  · exact ⟨_,_,by omega,h31,cSolo1200k2_31⟩
  by_cases h33 : h ≤ 36
  · exact ⟨_,_,by omega,h33,cSolo1200k2_33⟩
  by_cases h37 : h ≤ 43
  · exact ⟨_,_,by omega,h37,cSolo1200k2_37⟩
  by_cases h44 : h ≤ 51
  · exact ⟨_,_,by omega,h44,cSolo1200k2_44⟩
  by_cases h52 : h ≤ 60
  · exact ⟨_,_,by omega,h52,cSolo1200k2_52⟩
  by_cases h61 : h ≤ 71
  · exact ⟨_,_,by omega,h61,cSolo1200k2_61⟩
  exact ⟨_,_,by omega,by omega,cSolo1200k2_72⟩

end Conjectures.Erdos272.ShortBound.Slope
