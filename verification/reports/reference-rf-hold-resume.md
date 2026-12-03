# Reference ADD x2/x3 hold proof

This work completes the existing selected-path proof for the current reference model. It does not discharge an original NutCore assertion or establish a reset-reachable execution.

The first resumed compilation exposed a proof-script issue in the path-condition adapter: `try (apply Guards; repeat ...)` could leave an impossible empty-list membership goal for guards outside the 77-entry common table. The corrected adapter uses `try solve [...]` so partial attempts roll back, then supplies the actual target identifier to the 12-extra-guard theorem. No condition or circuit semantics was weakened.

Planned validated interfaces:

- Same actual view: internal ADD instruction 14936, valid 9772, and reset 8902 inactive imply next x2/x3 equals `fit64` of current x2/x3.
- Two linked actual views: the preceding edge supplies 64-bit register widths, allowing exact next=current without a width premise.
- Three linked actual views: current x2/x3 after the ADD edge equals current x2/x3 before it.
- Architectural wrapper: input ADD 9773, valid 9772, M-mode privilege 9626, and inactive reset imply the three-view current-state hold; actual fetch bypass and instruction transport derive internal instruction 14936.

Status: all three modules compiled with exit code 0 and Closed under the global context. Source/object hashes, exact remaining premises, and log paths are recorded in reference-rf-hold-validation.json. No separate recursive coqchk has been run for this bundle.
