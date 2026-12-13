import KupapLimits.Basic
import KupapLimits.Generated

open KupapLimits.Generated

/-
`lake build` elaborates every theorem.
These commands record the axioms of one theorem of each kind.
`tools/verify.py` prints the axioms of every theorem.
-/

#print axioms sanction_count
#print axioms terms_within_limits
#print axioms driving_bans
#print axioms not_for_court_yet_only_the_court_rule_yields
#print axioms KupapLimits.nothing_applies_of_sole_kind
