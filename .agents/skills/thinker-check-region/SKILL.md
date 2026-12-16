---
name: thinker-check-region
description: Decide nonemptiness of closed rational interval constraints with an explicit anchor, retaining a witness or conflicting bounds.
---

# Check region

Use `intersect` when the question needs an admissible input or a nonvacuity
check. Intersect the declared domain with every supplied coordinate constraint.
Keep anchor-relative bounds relative to that fixed anchor. Return a point in
the intersection or a coordinate whose lower bound exceeds its upper bound.

An empty precondition makes a universal implication vacuous; it does not
refute that implication. A request for nonvacuous verification remains unmet.
Input feasibility alone says nothing about a model's outputs. Unsupported
constraint forms need another checker, not an invented interval approximation.

The executable handler in `thinker/goal_analysis.py` reuses `interval_check`.
