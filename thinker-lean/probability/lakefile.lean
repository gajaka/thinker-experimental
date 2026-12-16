import Lake
open Lake DSL

package ThinkerProbabilityBridge where
  fixedToolchain := true

require PPGraph from git "https://github.com/gajaka/ppg-lean" @ "03ffc2dd94fcdd5914e7dc184444a988d682a042"

-- Override PPGraph's release-candidate Mathlib with the stable Lean 4.37 port.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "049bf0bfb33969e3d85fa08e6dc59ed24733d265"
