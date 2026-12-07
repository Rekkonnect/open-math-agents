import Mathlib

/-!
# Erdos 713: the C4 obstruction for the K_2 join

`F` has 18 four-cycles.  This file records the explicit list and checks the
finite fact used for the `K_2`-join obstruction: no set of two F-vertices hits
all 18 C4s.  Consequently, if `H` is C4-free then `K_2 v H` is F-free.

The stronger statement (no set of five vertices hits all C4s; the minimum cover
has size 6) is checked in `c4cover.py`; the `K_2` case suffices for the
polarity-graph family.

No W-ext or target claim is made.
-/

set_option maxHeartbeats 1000000

namespace Erdos713C4

abbrev FV := Fin 22

/-- The 18 four-cycles of F, as vertex sets (points 0..9, witnesses 10..21). -/
def c4s : List (Finset FV) :=
  [ {0, 1, 10, 11},
    {0, 4, 10, 11},
    {0, 7, 20, 21},
    {0, 9, 20, 21},
    {1, 2, 16, 17},
    {1, 4, 10, 11},
    {1, 6, 16, 17},
    {2, 5, 14, 15},
    {2, 6, 16, 17},
    {2, 8, 14, 15},
    {3, 4, 12, 13},
    {3, 5, 12, 13},
    {3, 6, 18, 19},
    {3, 7, 18, 19},
    {4, 5, 12, 13},
    {5, 8, 14, 15},
    {6, 7, 18, 19},
    {7, 9, 20, 21} ]

/-- No pair of F-vertices hits all 18 four-cycles.  Hence `F` minus any two
vertices still contains a C4.  (The stronger no-5-cover statement, minimum
cover 6, is checked in `c4cover.py`.) -/
theorem c4_no_two_cover_pair (u v : FV) :
    ∃ c ∈ c4s, u ∉ c ∧ v ∉ c := by
  fin_cases u <;> fin_cases v <;> decide

end Erdos713C4

#print axioms Erdos713C4.c4_no_two_cover_pair
