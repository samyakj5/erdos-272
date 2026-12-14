module

public import Conjectures.Erdos272.CoprimeCheck
public import Conjectures.Erdos272.CoprimeWindow0
public import Conjectures.Erdos272.CoprimeWindow124
public import Conjectures.Erdos272.CoprimeWindow176
public import Conjectures.Erdos272.CoprimeWindow216
public import Conjectures.Erdos272.CoprimeWindow250
public import Conjectures.Erdos272.CoprimeWindow280
public import Conjectures.Erdos272.CoprimeWindow307
public import Conjectures.Erdos272.CoprimeWindow332
public import Conjectures.Erdos272.CoprimeWindow355
public import Conjectures.Erdos272.CoprimeWindow377
public import Conjectures.Erdos272.CoprimeWindow397
public import Conjectures.Erdos272.CoprimeWindow417
public import Conjectures.Erdos272.CoprimeWindow436
public import Conjectures.Erdos272.CoprimeWindow454
public import Conjectures.Erdos272.CoprimeWindow471
public import Conjectures.Erdos272.CoprimeWindow488
public import Conjectures.Erdos272.CoprimeWindow504
public import Conjectures.Erdos272.CoprimeWindow520
public import Conjectures.Erdos272.CoprimeWindow535
public import Conjectures.Erdos272.CoprimeWindow550
public import Conjectures.Erdos272.CoprimeWindow564
public import Conjectures.Erdos272.CoprimeWindow570

@[expose] public section
namespace Conjectures.Erdos272.ReserveGrid.Plane
open Finset
noncomputable section
open scoped Classical


theorem checked : Checked 574 := by
  intro i hi
  by_cases h0 : i < 124
  · exact block_lines cells_0 (by omega) h0
  by_cases h124 : i < 176
  · exact block_lines cells_124 (by omega) h124
  by_cases h176 : i < 216
  · exact block_lines cells_176 (by omega) h176
  by_cases h216 : i < 250
  · exact block_lines cells_216 (by omega) h216
  by_cases h250 : i < 280
  · exact block_lines cells_250 (by omega) h250
  by_cases h280 : i < 307
  · exact block_lines cells_280 (by omega) h280
  by_cases h307 : i < 332
  · exact block_lines cells_307 (by omega) h307
  by_cases h332 : i < 355
  · exact block_lines cells_332 (by omega) h332
  by_cases h355 : i < 377
  · exact block_lines cells_355 (by omega) h355
  by_cases h377 : i < 397
  · exact block_lines cells_377 (by omega) h377
  by_cases h397 : i < 417
  · exact block_lines cells_397 (by omega) h397
  by_cases h417 : i < 436
  · exact block_lines cells_417 (by omega) h417
  by_cases h436 : i < 454
  · exact block_lines cells_436 (by omega) h436
  by_cases h454 : i < 471
  · exact block_lines cells_454 (by omega) h454
  by_cases h471 : i < 488
  · exact block_lines cells_471 (by omega) h471
  by_cases h488 : i < 504
  · exact block_lines cells_488 (by omega) h488
  by_cases h504 : i < 520
  · exact block_lines cells_504 (by omega) h504
  by_cases h520 : i < 535
  · exact block_lines cells_520 (by omega) h520
  by_cases h535 : i < 550
  · exact block_lines cells_535 (by omega) h535
  by_cases h550 : i < 564
  · exact block_lines cells_550 (by omega) h550
  by_cases h564 : i < 570
  · exact block_lines cells_564 (by omega) h564
  exact block_lines cells_570 (by omega) hi

end
end Conjectures.Erdos272.ReserveGrid.Plane

