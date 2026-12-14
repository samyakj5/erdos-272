module

public import Conjectures.Erdos272.CoprimePlane

@[expose] public section
namespace Conjectures.Erdos272.ReserveGrid.Plane

set_option maxRecDepth 64000
set_option maxHeartbeats 42000000

theorem cells_307 : block 307 25 = true := by decide +kernel

end Conjectures.Erdos272.ReserveGrid.Plane
