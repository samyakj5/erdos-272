module

public import LeanNext.StarCertIntervals000
public import LeanNext.StarCertIntervals003
public import LeanNext.StarCertIntervals006
public import LeanNext.StarCertIntervals009
public import LeanNext.StarCertIntervals012
public import LeanNext.StarCertIntervals015
public import LeanNext.StarCertIntervals018
public import LeanNext.StarCertIntervals021
public import LeanNext.StarCertIntervals024
public import LeanNext.StarCertIntervals027
public import LeanNext.StarCertIntervals030
public import LeanNext.StarCertIntervals033
public import LeanNext.StarCertIntervals036
public import LeanNext.StarCertIntervals039
public import LeanNext.StarCertIntervals042
public import LeanNext.StarCertIntervals045
public import LeanNext.StarCertIntervals048
public import LeanNext.StarCertIntervals051
public import LeanNext.StarCertIntervals054
public import LeanNext.StarCertIntervals057
public import LeanNext.StarCertIntervals060
public import LeanNext.StarCertIntervals063
public import LeanNext.StarCertIntervals066
public import LeanNext.StarCertIntervals069
public import LeanNext.StarCertIntervals072
public import LeanNext.StarCertIntervals075
public import LeanNext.StarCertIntervals078
public import LeanNext.StarCertIntervals081
public import LeanNext.StarCertIntervals084
public import LeanNext.StarCertIntervals087
public import LeanNext.StarCertIntervals090
public import LeanNext.StarCertIntervals093
public import LeanNext.StarCertIntervals096
public import LeanNext.StarCertIntervals099
public import LeanNext.StarCertIntervals102
public import LeanNext.StarCertIntervals105
public import LeanNext.StarCertIntervals108
public import LeanNext.StarCertIntervals111
public import LeanNext.StarCertIntervals114
public import LeanNext.StarCertIntervals117
public import LeanNext.StarCertIntervals120
public import LeanNext.StarCertIntervals123
public import LeanNext.StarCertIntervals126
public import LeanNext.StarCertIntervals129
public import LeanNext.StarCertIntervals132
public import LeanNext.StarCertIntervals135
public import LeanNext.StarCertIntervals138
public import LeanNext.StarCertIntervals141
public import LeanNext.StarCertIntervals144
public import LeanNext.StarCertIntervals147
public import LeanNext.StarCertIntervals150
public import LeanNext.StarCertIntervals153
public import LeanNext.StarCertIntervals156
public import LeanNext.StarCertIntervals159
public import LeanNext.StarCertIntervals162
public import LeanNext.StarCertIntervals165
public import LeanNext.StarCertIntervals168
public import LeanNext.StarCertIntervals171
public import LeanNext.StarCertIntervals174
public import LeanNext.StarCertPrimitive000
public import LeanNext.StarCertSupporting001
public import LeanNext.StarCertSupporting129
public import LeanNext.StarCertClips000
public import LeanNext.StarCertWidths000
public import LeanNext.StarCertWidths008
public import LeanNext.StarCertWidths016
public import LeanNext.StarCertWidths024
public import LeanNext.StarCertWidths032
public import LeanNext.StarCertWidths040
public import LeanNext.StarCertWidths048
public import LeanNext.StarCertWidths056
public import LeanNext.StarCertWidths064
public import LeanNext.StarCertWidths072
public import LeanNext.StarCertWidths080
public import LeanNext.StarCertWidths088
public import LeanNext.StarCertWidths096
public import LeanNext.StarCertWidths104
public import LeanNext.StarCertWidths112
public import LeanNext.StarCertWidths120
public import LeanNext.StarCertWidths128
public import LeanNext.StarCertWidths136
public import LeanNext.StarCertWidths144
public import LeanNext.StarCertWidths152
public import LeanNext.StarCertWidths160
public import LeanNext.StarCertWidths168
public import LeanNext.StarCertMonotone000

/-! paper/tex/pairs.tex, (eq:pairs-window). Combine the complete row ranges for the price sheet. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem allIntervals : StarSplit.Pass (StarIntervalTable.row N table) 0 175 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        (StarSplit.combine
          (StarSplit.combine
            partIntervals000
            (StarSplit.combine
              partIntervals003
              partIntervals006))
          (StarSplit.combine
            (StarSplit.combine
              partIntervals009
              partIntervals012)
            (StarSplit.combine
              partIntervals015
              partIntervals018)))
        (StarSplit.combine
          (StarSplit.combine
            partIntervals021
            (StarSplit.combine
              partIntervals024
              partIntervals027))
          (StarSplit.combine
            (StarSplit.combine
              partIntervals030
              partIntervals033)
            (StarSplit.combine
              partIntervals036
              partIntervals039))))
      (StarSplit.combine
        (StarSplit.combine
          (StarSplit.combine
            partIntervals042
            (StarSplit.combine
              partIntervals045
              partIntervals048))
          (StarSplit.combine
            (StarSplit.combine
              partIntervals051
              partIntervals054)
            (StarSplit.combine
              partIntervals057
              partIntervals060)))
        (StarSplit.combine
          (StarSplit.combine
            (StarSplit.combine
              partIntervals063
              partIntervals066)
            (StarSplit.combine
              partIntervals069
              partIntervals072))
          (StarSplit.combine
            (StarSplit.combine
              partIntervals075
              partIntervals078)
            (StarSplit.combine
              partIntervals081
              partIntervals084)))))
    (StarSplit.combine
      (StarSplit.combine
        (StarSplit.combine
          (StarSplit.combine
            partIntervals087
            (StarSplit.combine
              partIntervals090
              partIntervals093))
          (StarSplit.combine
            (StarSplit.combine
              partIntervals096
              partIntervals099)
            (StarSplit.combine
              partIntervals102
              partIntervals105)))
        (StarSplit.combine
          (StarSplit.combine
            (StarSplit.combine
              partIntervals108
              partIntervals111)
            (StarSplit.combine
              partIntervals114
              partIntervals117))
          (StarSplit.combine
            (StarSplit.combine
              partIntervals120
              partIntervals123)
            (StarSplit.combine
              partIntervals126
              partIntervals129))))
      (StarSplit.combine
        (StarSplit.combine
          (StarSplit.combine
            partIntervals132
            (StarSplit.combine
              partIntervals135
              partIntervals138))
          (StarSplit.combine
            (StarSplit.combine
              partIntervals141
              partIntervals144)
            (StarSplit.combine
              partIntervals147
              partIntervals150)))
        (StarSplit.combine
          (StarSplit.combine
            (StarSplit.combine
              partIntervals153
              partIntervals156)
            (StarSplit.combine
              partIntervals159
              partIntervals162))
          (StarSplit.combine
            (StarSplit.combine
              partIntervals165
              partIntervals168)
            (StarSplit.combine
              partIntervals171
              partIntervals174))))))

theorem allPrimitive : StarSplit.Pass (StarIntervalTable.rootRow N roots) 0 175 :=
  partPrimitive000

theorem allSupporting : StarSplit.Pass (StarSplit.checkRoot D hull N) 1 175 :=
  (StarSplit.combine
    partSupporting001
    partSupporting129)

theorem allClips : StarSplit.Pass (StarSplit.checkClip hull N) 0 173 :=
  partClips000

theorem allWidths : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 0 173 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        (StarSplit.combine
          partWidths000
          partWidths008)
        (StarSplit.combine
          partWidths016
          (StarSplit.combine
            partWidths024
            partWidths032)))
      (StarSplit.combine
        (StarSplit.combine
          partWidths040
          (StarSplit.combine
            partWidths048
            partWidths056))
        (StarSplit.combine
          partWidths064
          (StarSplit.combine
            partWidths072
            partWidths080))))
    (StarSplit.combine
      (StarSplit.combine
        (StarSplit.combine
          partWidths088
          partWidths096)
        (StarSplit.combine
          partWidths104
          (StarSplit.combine
            partWidths112
            partWidths120)))
      (StarSplit.combine
        (StarSplit.combine
          partWidths128
          (StarSplit.combine
            partWidths136
            partWidths144))
        (StarSplit.combine
          partWidths152
          (StarSplit.combine
            partWidths160
            partWidths168)))))

theorem allMonotone : StarSplit.Pass (StarSplit.checkMono sheet) 0 173 :=
  partMonotone000

end Conjectures.Erdos272.Middle.StarEntries.Cert

namespace Conjectures.Erdos272.Middle.StarEntries

theorem certified : StarBoxes.Certified sheet := by
  have ready : StarIntervalTable.Ready N table :=
    ⟨by decide +kernel, fun t ht => Cert.allIntervals t (Nat.zero_le t) (Nat.lt_succ_of_le ht)⟩
  have rootReady : StarIntervalTable.RootReady N roots :=
    fun r hr => Cert.allPrimitive r (Nat.zero_le r) (Nat.lt_succ_of_le hr)
  exact StarSheet.certified (S := sheet) (H := hull) ready rootReady
    Cert.allSupporting Cert.allClips Cert.allWidths Cert.allMonotone

end Conjectures.Erdos272.Middle.StarEntries
