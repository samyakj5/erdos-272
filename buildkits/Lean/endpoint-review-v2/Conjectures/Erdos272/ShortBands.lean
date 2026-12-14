module

public import Conjectures.Erdos272.ShortCertificate

/-! Deficit intervals for all admissible sizes of the shortest avoider. Evaluated in the kernel. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem band2 : ∃ rows, validates 2 19 251000 rows = true := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem band20 : ∃ rows, validates 20 25 251000 rows = true := by
  refine ⟨[(51625,1,2),
    (31391,2,11),
    (21364,3,10),
    (12286,3,12),
    (2957,3,14),
    (0,3,10)],?_⟩
  decide +kernel

theorem band26 : ∃ rows, validates 26 29 251000 rows = true := by
  refine ⟨[(98606,1,2),
    (51940,3,6),
    (32950,4,9),
    (22417,4,9),
    (14602,4,10),
    (3320,5,16),
    (0,5,9)],?_⟩
  decide +kernel

theorem band30 : ∃ rows, validates 30 32 251000 rows = true := by
  refine ⟨[(105717,3,2),
    (56675,4,5),
    (40093,5,6),
    (29575,5,7),
    (22506,5,8),
    (16680,5,10),
    (7068,6,16),
    (390,6,12),
    (0,2,5)],?_⟩
  decide +kernel

theorem band33 : ∃ rows, validates 33 35 251000 rows = true := by
  refine ⟨[(108342,4,2),
    (60601,5,5),
    (46857,6,5),
    (37293,6,7),
    (26635,6,16),
    (19109,7,20),
    (13580,7,16),
    (7571,7,16),
    (0,7,16)],?_⟩
  decide +kernel

theorem band36 : ∃ rows, validates 36 37 251000 rows = true := by
  refine ⟨[(105558,5,2),
    (58916,6,5),
    (46304,6,5),
    (38541,7,6),
    (29056,7,14),
    (21650,7,20),
    (17890,7,14),
    (13623,8,16),
    (8991,8,16),
    (0,7,14)],?_⟩
  decide +kernel

theorem band38 : ∃ rows, validates 38 39 251000 rows = true := by
  refine ⟨[(106804,6,2),
    (61870,6,5),
    (49710,7,5),
    (37858,7,13),
    (31873,8,14),
    (26230,8,20),
    (21942,8,23),
    (17653,8,30),
    (12580,8,30),
    (4256,8,16),
    (0,6,6)],?_⟩
  decide +kernel

theorem band40 : ∃ rows, validates 40 41 251000 rows = true := by
  refine ⟨[(107956,6,2),
    (69437,7,4),
    (53887,7,7),
    (43797,8,11),
    (38087,8,13),
    (33736,8,18),
    (30853,8,20),
    (27550,9,30),
    (24806,9,35),
    (22053,9,26),
    (17748,9,26),
    (12694,8,14),
    (3341,8,13),
    (0,6,5)],?_⟩
  decide +kernel

theorem band42 : ∃ rows, validates 42 43 251000 rows = true := by
  refine ⟨[(109204,7,2),
    (72277,8,4),
    (59132,8,6),
    (49145,8,11),
    (42267,9,18),
    (37637,9,26),
    (35009,9,26),
    (32034,9,26),
    (28543,9,26),
    (24897,9,20),
    (20042,9,20),
    (14160,9,13),
    (3709,9,13),
    (0,6,5)],?_⟩
  decide +kernel

theorem band44 : ∃ rows, validates 44 46 251000 rows = true := by
  refine ⟨[(114682,8,2),
    (79493,9,4),
    (67302,9,6),
    (58124,9,12),
    (52665,9,18),
    (48704,9,18),
    (45258,9,18),
    (41274,9,23),
    (37307,9,23),
    (33847,9,18),
    (29852,9,18),
    (24702,9,20),
    (20143,9,12),
    (13069,9,12),
    (956,9,12),
    (0,3,4)],?_⟩
  decide +kernel

theorem band47 : ∃ rows, validates 47 50 251000 rows = true := by
  refine ⟨[(110004,9,2),
    (75974,9,4),
    (65419,9,6),
    (57331,10,9),
    (50860,10,11),
    (45016,10,12),
    (39339,10,14),
    (32964,10,16),
    (25523,10,18),
    (18838,10,11),
    (11227,9,9),
    (0,8,9)],?_⟩
  decide +kernel

theorem band51 : ∃ rows, validates 51 55 251000 rows = true := by
  refine ⟨[(98978,9,2),
    (66724,10,4),
    (56744,10,4),
    (45112,10,11),
    (35456,10,12),
    (28050,10,9),
    (19416,10,9),
    (7358,10,10),
    (0,8,5)],?_⟩
  decide +kernel

theorem band56 : ∃ rows, validates 56 63 251000 rows = true := by
  refine ⟨[(88011,10,2),
    (59268,11,3),
    (47454,11,4),
    (39356,11,5),
    (29561,11,8),
    (18150,11,9),
    (4311,11,9),
    (0,7,4)],?_⟩
  decide +kernel

theorem band64 : ∃ rows, validates 64 74 251000 rows = true := by
  refine ⟨[(74115,11,2),
    (45986,12,3),
    (34099,12,4),
    (22842,12,5),
    (8720,12,7),
    (0,8,5)],?_⟩
  decide +kernel

theorem band75 : ∃ rows, validates 75 89 251000 rows = true := by
  refine ⟨[(60563,12,2),
    (33494,14,3),
    (19465,13,4),
    (5131,13,5),
    (0,10,3)],?_⟩
  decide +kernel

theorem band90 : ∃ rows, validates 90 111 251000 rows = true := by
  refine ⟨[(48712,14,2),
    (23356,16,3),
    (8586,15,4),
    (0,9,4)],?_⟩
  decide +kernel

theorem band112 : ∃ rows, validates 112 144 251000 rows = true := by
  refine ⟨[(39397,16,2),
    (16302,18,3),
    (0,16,5)],?_⟩
  decide +kernel

theorem band145 : ∃ rows, validates 145 179 251000 rows = true := by
  refine ⟨[(31687,18,2),
    (12139,18,3),
    (0,14,4)],?_⟩
  decide +kernel

theorem band180 : ∃ rows, validates 180 219 251000 rows = true := by
  refine ⟨[(26841,18,2),
    (8743,18,3),
    (0,14,3)],?_⟩
  decide +kernel

theorem band220 : ∃ rows, validates 220 0 251000 rows = true := by
  refine ⟨[(20412,18,2),
    (4724,18,3),
    (561,18,4),
    (0,18,4)],?_⟩
  decide +kernel

end ShortBound

end
end Conjectures.Erdos272
