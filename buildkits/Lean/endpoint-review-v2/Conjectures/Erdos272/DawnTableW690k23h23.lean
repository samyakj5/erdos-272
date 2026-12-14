module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW690k23h23 : Mid.Policy := ⟨690, 739, 8, 5, 10952, 100158, false⟩

private theorem gainW690k23h23 : WorstPoint.Gram.checkGain false 23 47052 690 50 = true := by
  decide +kernel

private theorem tollW690k23h23 : WorstPoint.hitToll policyW690k23h23 23 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW690k23h23_0 : entry false policyW690k23h23 23 23 254000 176372 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_1 : entry false policyW690k23h23 23 23 176372 170929 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_2 : entry false policyW690k23h23 23 23 170929 168509 6 1656945 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_3 : entry false policyW690k23h23 23 23 168509 167546 6 1645195 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_4 : entry false policyW690k23h23 23 23 167546 166862 6 1640496 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_5 : entry false policyW690k23h23 23 23 166862 166289 6 1637150 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_6 : entry false policyW690k23h23 23 23 166289 165697 6 1634342 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_7 : entry false policyW690k23h23 23 23 165697 165064 6 1631436 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_8 : entry false policyW690k23h23 23 23 165064 164430 6 1628324 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_9 : entry false policyW690k23h23 23 23 164430 163766 6 1625200 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_10 : entry false policyW690k23h23 23 23 163766 163128 6 1621922 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_11 : entry false policyW690k23h23 23 23 163128 162436 6 1618766 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_12 : entry false policyW690k23h23 23 23 162436 161779 6 1615334 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_13 : entry false policyW690k23h23 23 23 161779 161114 6 1612072 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_14 : entry false policyW690k23h23 23 23 161114 160417 6 1608762 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_15 : entry false policyW690k23h23 23 23 160417 159740 6 1605284 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_16 : entry false policyW690k23h23 23 23 159740 159068 6 1601900 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_17 : entry false policyW690k23h23 23 23 159068 158364 6 1598534 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_18 : entry false policyW690k23h23 23 23 158364 157696 6 1595000 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_19 : entry false policyW690k23h23 23 23 157696 157044 6 1591640 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_20 : entry false policyW690k23h23 23 23 157044 156427 6 1588352 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_21 : entry false policyW690k23h23 23 23 156427 155688 6 1585236 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_22 : entry false policyW690k23h23 23 23 155688 154880 6 1581494 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_23 : entry false policyW690k23h23 23 23 154880 154093 5 1577392 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_24 : entry false policyW690k23h23 23 23 154093 153248 5 1573388 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_25 : entry false policyW690k23h23 23 23 153248 152387 5 1569078 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_26 : entry false policyW690k23h23 23 23 152387 151417 5 1564672 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_27 : entry false policyW690k23h23 23 23 151417 150400 5 1559694 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_28 : entry false policyW690k23h23 23 23 150400 149241 5 1554458 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_29 : entry false policyW690k23h23 23 23 149241 148000 5 1548470 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_30 : entry false policyW690k23h23 23 23 148000 146719 5 1542032 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_31 : entry false policyW690k23h23 23 23 146719 145394 5 1535358 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_32 : entry false policyW690k23h23 23 23 145394 143998 5 1528424 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_33 : entry false policyW690k23h23 23 23 143998 142465 5 1521084 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_34 : entry false policyW690k23h23 23 23 142465 140882 5 1512982 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_35 : entry false policyW690k23h23 23 23 140882 139033 5 1504572 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_36 : entry false policyW690k23h23 23 23 139033 137043 5 1494686 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_37 : entry false policyW690k23h23 23 23 137043 134953 5 1483974 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_38 : entry false policyW690k23h23 23 23 134953 132738 5 1472638 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_39 : entry false policyW690k23h23 23 23 132738 130321 5 1460530 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_40 : entry false policyW690k23h23 23 23 130321 127698 5 1447202 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_41 : entry false policyW690k23h23 23 23 127698 124901 5 1432596 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_42 : entry false policyW690k23h23 23 23 124901 117240 5 1416854 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_43 : entry false policyW690k23h23 23 23 117240 105913 5 1372814 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_44 : entry false policyW690k23h23 23 23 105913 87824 5 1304972 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_45 : entry false policyW690k23h23 23 23 87824 66712 5 1188606 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_46 : entry false policyW690k23h23 23 23 66712 40791 5 1036348 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_47 : entry false policyW690k23h23 23 23 40791 4359 5 811072 0 1000000 = true := by
  decide +kernel

private theorem partW690k23h23_48 : entry false policyW690k23h23 23 23 4359 0 2 267292 0 1000000 = true := by
  decide +kernel

private theorem chainW690k23h23_41 : ChainAt false policyW690k23h23 23 23 127698 0 1000000 :=
  ChainAt.cons partW690k23h23_41 (ChainAt.cons partW690k23h23_42 (ChainAt.cons partW690k23h23_43 (ChainAt.cons partW690k23h23_44 (ChainAt.cons partW690k23h23_45 (ChainAt.cons partW690k23h23_46 (ChainAt.cons partW690k23h23_47 (ChainAt.endAt partW690k23h23_48)))))))

private theorem chainW690k23h23_27 : ChainAt false policyW690k23h23 23 23 151417 0 1000000 :=
  ChainAt.cons partW690k23h23_27 (ChainAt.cons partW690k23h23_28 (ChainAt.cons partW690k23h23_29 (ChainAt.cons partW690k23h23_30 (ChainAt.cons partW690k23h23_31 (ChainAt.cons partW690k23h23_32 (ChainAt.cons partW690k23h23_33 (ChainAt.cons partW690k23h23_34 (ChainAt.cons partW690k23h23_35 (ChainAt.cons partW690k23h23_36 (ChainAt.cons partW690k23h23_37 (ChainAt.cons partW690k23h23_38 (ChainAt.cons partW690k23h23_39 (ChainAt.cons partW690k23h23_40 (chainW690k23h23_41))))))))))))))

private theorem chainW690k23h23_13 : ChainAt false policyW690k23h23 23 23 161779 0 1000000 :=
  ChainAt.cons partW690k23h23_13 (ChainAt.cons partW690k23h23_14 (ChainAt.cons partW690k23h23_15 (ChainAt.cons partW690k23h23_16 (ChainAt.cons partW690k23h23_17 (ChainAt.cons partW690k23h23_18 (ChainAt.cons partW690k23h23_19 (ChainAt.cons partW690k23h23_20 (ChainAt.cons partW690k23h23_21 (ChainAt.cons partW690k23h23_22 (ChainAt.cons partW690k23h23_23 (ChainAt.cons partW690k23h23_24 (ChainAt.cons partW690k23h23_25 (ChainAt.cons partW690k23h23_26 (chainW690k23h23_27))))))))))))))

private theorem coverW690k23h23 : Covers false policyW690k23h23 23 23 :=
  ChainAt.cons partW690k23h23_0 (ChainAt.cons partW690k23h23_1 (ChainAt.cons partW690k23h23_2 (ChainAt.cons partW690k23h23_3 (ChainAt.cons partW690k23h23_4 (ChainAt.cons partW690k23h23_5 (ChainAt.cons partW690k23h23_6 (ChainAt.cons partW690k23h23_7 (ChainAt.cons partW690k23h23_8 (ChainAt.cons partW690k23h23_9 (ChainAt.cons partW690k23h23_10 (ChainAt.cons partW690k23h23_11 (ChainAt.cons partW690k23h23_12 (chainW690k23h23_13)))))))))))))

theorem rangeW690k23h23 : Section false 690 739 23 23 :=
  section_of (p:=10952) (u:=100158) (P:=47052) coverW690k23h23 tollW690k23h23 gainW690k23h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
