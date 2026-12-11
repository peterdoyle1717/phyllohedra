import Chambers.SixNet.Upper.Contour205
import Chambers.SixNet.Upper.Cycles225
import Chambers.SixNet.Upper.Left225o
import Chambers.SixNet.Upper.Orbit221o

/-! Chair's composition file, item 381(c): no new mathematics. `leftPeels` composes Opus's
`R225o.leftPeels_of_firstStates` with Sol's `R225.firstStates`; `sixNetUpper_of_routeContour` feeds it, with
`R221o.contourOrbit`, to `R205.sixNetUpper_of_actual`, so the upper bound rests on `R203.RouteContour` alone. -/

namespace Chambers.C226

/-- PROVED (composition): `LeftPeels` on every net. -/
theorem leftPeels {n : ℕ} (N : Net n) : R205.LeftPeels N :=
  R225o.leftPeels_of_firstStates R225.firstStates

/-- PROVED (composition): `RouteContour` gives the upper bound. -/
theorem sixNetUpper_of_routeContour {n : ℕ} {N : Net n} (hR : R203.RouteContour N) : SixNetUpper N :=
  R205.sixNetUpper_of_actual hR (R221o.contourOrbit N) (R205.actualContourPeel_of_leftPeels (leftPeels N))

end Chambers.C226
