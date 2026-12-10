# UInt arithmetic conversion sign-extension bug

Status: the tool-semantics bug is confirmed and the canonical source is corrected. The corrected library regression and original eight-assertion rebuild have passed; full-range actual reference MULHSU arithmetic has also passed recursive kernel checking. No concrete full-run assertion counterexample was constructed. No original assertion is newly discharged or classified as violated by this report.

Before correction, `verification/firrtl2coq/src/Firrtl_with_implicit_widths.v:562` implemented `Ucvt` on `Fuint w` as `sext 1 b`; the frozen memory-clock-worktree copy still retains that historical definition. The result type is correctly inferred as `Fsint (w + 1)` at line 1474, but the value operation must be `zext 1 b`.

The specification requires `cvt` to produce a signed integer with the same numerical value as its argument, widening UInt by one bit. Thus the new most significant bit of a UInt conversion must be zero. [FIRRTL specification, Arithmetic Convert to Signed Operation](https://raw.githubusercontent.com/chipsalliance/firrtl-spec/main/spec.md#arithmetic-convert-to-signed-operation)

For an input UInt64 with numeric value `u` whose bit 63 is set, the historical `sext 1` expression denotes signed value `u - 2^64`, whereas the required conversion denotes `u`. This is a general symbolic analysis, not a generated concrete processor trace.

The current generated NutCore AST contains exactly one `Ucvt`: `lo_module_0_stmt_43042`, sink 23344, applied to UInt64 reference source 23346. The latter aliases reference RF operand 22466. This is the right unsigned operand of the reference MULHSU class (guard 23269, result 23338). The following signed multiply and tail/casts therefore do not implement the intended signed-by-unsigned product for all operands under the old frozen semantics. The DUT multiplier explicitly constructs a zero-extended right operand for its MULHSU mode, so it does not share this particular `Ucvt` expression.

This blocks a full-range ISA arithmetic adapter for reference MULHSU on the old frozen ABI. Do not hide the bug with a whole-run restriction on operand bit 63, final result equality, or an opcode whitelist. Keep the corresponding original assertion Admitted unless its complete authorized obligation is proved after semantic correction.

The minimal one-line fix in `firrtl2coq-ucvt-uint-zero-extension.patch` was applied to the canonical source by the parent task. The frozen worktree library remains unchanged. Corrected-ABI validation uses a rebuilt library and newly compiled proof objects; copying old `.vo` files is not certification.

Reusable regression source: `verification/regressions/UcvtUIntRegression.v`. It states universal UInt zero-extension/value-preservation, SInt identity, and empty-vector behavior. The first theorem is expected to fail under the old semantics; it is intentionally outside `proof/` and must only join the corrected ABI validation.

Required validation after correction: preserve UInt numeric value at all widths (including width zero), retain SInt identity behavior, confirm the generated MULHSU Ucvt result uses zero extension, and rebuild/recheck all dependent artifacts. No generated AST statement or original assertion statement needs to be rewritten for this correction.

Parent correction update: the canonical correction and fresh 51-file library build passed. All four generic regression laws and full recursive checking passed (125.61 seconds). The parent recompiled the original eight assertion proofs from zero and passed complete recursive validation; see `ucvt-fixed-original-eight-root-audit.json`. The corrected library is `verification/build/firrtl-ucvt-fixed/verification/firrtl2coq`. Full-range actual reference MULHSU arithmetic, including unsigned RHS bit63=1, passed recursive checking in 467.65 seconds with independent source/vo hashes checked; see `ucvt-fixed-reference-mulhsu-root-audit.json`. This arithmetic helper adds no original assertion completion. Old-ABI evidence remains identified separately.
