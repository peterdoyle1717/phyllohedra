import Chambers.SixNet.Lower

set_option maxHeartbeats 2000000
namespace Chambers.R179
-- Compatibility names for the committed lower-bound module.
export Chambers.SixNetLower (edgeVec_self edgeVec_swap bdry_mk bdry_degenerate bdry_of_faceMatch bdry_eq_sum list_sum_finset_sum next_injective sum_next squareTriangles_bdry stepSum step_bdry step_bdry_faces qt qt_zero qt_succ walkChain_row qt_winding stepSum_eq_zero_of_vertex qt_last linkAt_none link_len card_verts exists_balanced_row rowLen_le)
theorem next_val {c : ℕ} (i : Fin c) : (next i).val = if i.val + 1 = c then 0 else i.val + 1 := SixNetLower.next_val' i
end Chambers.R179
