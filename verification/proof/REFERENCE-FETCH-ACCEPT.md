# Reference instruction-fetch acceptance

This is an audit of the current reference implementation and generated AST, not a reachability proof or an ISA compliance claim. Scope and reference source are unchanged.

`41233` is `backend_wbu_checker_specCore_trans_resultStatus`. Its driver is statement 22946, an alias of 41234. It is specifically the result of `iFetchTrans(now.pc)` (RiscvCore.scala:133), used to select the supplied instruction or NOP at line 134. It does not mean that all instruction, interrupt, and exception checks have passed.

`core/tool/LoadStore.scala:109–132` defines `vmEnable = (satp.mode == 8) && (privilegeMode < 3)`. Disabled translation returns success directly. Consequently either M-mode, or a SATP mode other than 8, provides a sufficient ordinary branch for fetch success. This is a case split on reference architectural state, not an extra environment assumption. ADD encoding plus retirement-valid alone does not establish that state condition. In the Sv39 branch, one needs page-table success or a state/memory correspondence argument; that obligation remains open.

The 156-node dependency cone has six frontiers: privilegeMode 9626; satp 9650; mstatus 9688; and Anotherread PTE data 9765,9766,9767. Its first eight nodes are the SATP alias/extraction/equality, privilege alias/comparison and AND (statements 22791–22798). The final mux is statement 22945: `mux(34920,41235,true)`, followed by the 41233 alias. Statement 22944 gives 41235 UInt1 independently of its condition, so the disabled branch does not require any PTE value or status assumption.

Reference-specific caveats, not changes proposed here:

* `AddrRSWLegal` (LoadStore.scala:244–255) returns true unconditionally, with a FIXME about address checks/PMA/PMP. This explains why the fetch-status cone has no PC frontier.
* `LegalAddrStep5(isiFetch)` (165–170) is `mstatus.sum || isiFetch`; the instruction walk passes true. Thus this function always succeeds for instruction fetch. It should not be interpreted as a complete privilege/execute permission check.
* The instruction walker (389–510) rejects invalid PTEs and `!r && w`, and identifies a leaf with `r || x`. Whether the implementation fully enforces execute/user/accessed permissions requires a separate specification review. No reference repair, bus assumption, or instruction-scope restriction is introduced by this audit.

The local bypass theorem must be linked to the same actual execution view as the output/decode contracts. A condition on VM-enable is weaker than assuming the desired fetch status directly, but still requires derivation from architectural state to eliminate it in a complete retirement theorem.

## Checked interfaces

`ReferenceFetchFrontierTypes.v` proves, for one explicit `ActualFlatEdgeView.edge_view`, the architectural frontier types UInt2 (privilege) and UInt64 (SATP). The proof checks the actual declaration environment and every statement chunk for absence of Snode type overwrites, then applies the generic settle type-frame theorem. Its three assumption audits report `Closed under the global context`.

`ReferenceFetchBypass.v` uses actual AST slices, with chunk-position and module-membership certificates. The disabled branch requires the actual VM-enable node 34920 to contain false; it does not require or constrain PTE values. The M-mode branch derives that node value from actual privilege9626=3 through the original comparison and AND nodes, rather than assuming fetch success. All results refer to the exact store and types of the supplied edge view. Establishing privilege9626=3 from an initialized reachable architectural state remains a caller obligation; no M-mode-only verification scope is imposed.
