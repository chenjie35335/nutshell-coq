# Actual ADD output-selection types

`DUTAdd64SelectionTypes.v` proves all 21 type premises needed by
`add64_selected_actual_mux_chain` from 49 actual generated `Snode` equations.
The proof uses each equation's first component, never its value conclusion or
a desired DUT/reference equality.

The type dependency frontier contains only source1 41619 (UInt64), source2
41618 (UInt64), and input PC 41614 (UInt39). Opcode 45821 has UInt4 directly
from its actual extract expression. Function 41617's UInt7 remains an existing
selection/value obligation, not a dependency of the derived result types.
Mux selectors, comparison operands, extract payloads and right-shift amounts
are omitted only where the actual `LoFirrtl.type_of_fexpr` ignores them.

`add64_frontier_from_settle` closes all three frontier types directly from a
successful real settlement with the actual module's pending statements and
initial type environment. It reuses the closed node-only type frame, filter
preservation and find-to-type congruence lemmas. Thus those frontier types need
not remain assumptions of a final execution contract.

The public interface is in module
`DUTAdd64SelectionTypes.DUTAdd64SelectionTypes`:

- `add64_type_positions` and `add64_type_statements`: 49 actual statements in
  type dependency order, with locations also recorded in the audit JSON.
- `add64_type_equations`: `Forall` of the original typed-node equations.
- `add64_selection_types`: frontier types and those equations imply
  `add64_required_types`, the 21 requested left/right/opcode type facts.
- `add64_frontier_from_settle`: actual settlement success implies the frontier.

`python3 verification/scripts/add-selection-types.py --check` confirms the
selected source/AST positions. Python computes a candidate dependency table;
Coq checks the actual type derivation. Compilation succeeded and both public
lemmas print `Closed under the global context`. Final ADD aggregate recursive
kernel coverage is tracked separately by the integration owner.
