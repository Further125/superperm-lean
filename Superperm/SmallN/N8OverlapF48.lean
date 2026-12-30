import Superperm.SmallN.N8OverlapF48Data0
import Superperm.SmallN.N8OverlapF48Data1
import Superperm.SmallN.N8OverlapF48Data2
import Superperm.SmallN.N8OverlapF48Data3
import Superperm.SmallN.N8OverlapF48Data4
import Superperm.SmallN.N8OverlapF48Data5
import Superperm.SmallN.N8OverlapF48Data6
import Superperm.SmallN.N8OverlapF48Data7

set_option maxRecDepth 200000

namespace Superperm.SmallN.N8OverlapF48

open Superperm.SmallN.N8OverlapCore Superperm.SmallN.N8OverlapTrees
open Superperm.SmallN.N8OverlapF48Data0 Superperm.SmallN.N8OverlapF48Data1
open Superperm.SmallN.N8OverlapF48Data2 Superperm.SmallN.N8OverlapF48Data3
open Superperm.SmallN.N8OverlapF48Data4 Superperm.SmallN.N8OverlapF48Data5
open Superperm.SmallN.N8OverlapF48Data6 Superperm.SmallN.N8OverlapF48Data7

theorem f48_sym_all_ok :
    ∀ g < 40320, g ≤ permInvRank g →
      TreesOverlap (permToG32 g) true tree48 tree48 (triplesFor g triples36) := by
  intro g hg hsym
  have h :=
    rangeJoinSym sh_0_ok (rangeJoinSym sh_1_ok (rangeJoinSym sh_2_ok (rangeJoinSym sh_3_ok
      (rangeJoinSym sh_4_ok (rangeJoinSym sh_5_ok (rangeJoinSym sh_6_ok
        (rangeJoinSym sh_7_ok rangeEmptySym)))))))
  exact h g (Nat.zero_le g) hg hsym

end Superperm.SmallN.N8OverlapF48
