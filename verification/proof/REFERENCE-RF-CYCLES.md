# Reference RF cycle contracts

The real x2 and x3 physical state registers are IDs 9759 and 9757. Their UInt64 inactive-self declarations occur at actual statement positions 54146 and 54147; their synchronous update connections occur at 54531 and 54532. The connection RHS selects constant-zero nodes 9911/9909 when reset 8902 is nonzero, otherwise transition output ports 9910/9908.

`ReferenceRFStateBindings.v` certifies those exact AST positions, declaration uniqueness, no later drive, initial type frontiers and pending-store frames against `NutCoreModel`.

`ReferenceRFRegisterContracts.v` proves the actual next-register equations from the same successful edge view, and the separate current-register carry law between two linked successful evaluations. In particular reset on an edge makes the *next* values zero; only the following evaluation observes those zeros as current values. The proof never identifies a current register with its own next register. Both evaluations use the existing formal runner, choices, initialization and settlement; no additional execution filter is introduced.

The current contract does not yet prove ADD-to-rd1 preserves x2/x3: that requires selecting the real reference transition output branches. It also does not assert equality with DUT RF state or prove instruction retirement.

The ADD-to-rd1 hold extension selects 92 actual edges for x2 and 91 for x3. Twelve additional guards beyond the x1-output guard set are needed after destination mismatch. `ReferenceRFHoldExtraValues` checks their 29-node value-flow cone from the actual instruction and valid inputs; `ReferenceRFHoldExtraView` obtains the equations and input types from the same actual edge view. `ReferenceRFHoldPaths` checks the exact AST and path connectivity. These modules have compiled with closed assumption audits. The 1873-node `ReferenceRFHoldTypes` certificate checks all payload target types; its runtime frontier/equation adapter and final hold combination are still being compiled and are not yet claimed complete.
