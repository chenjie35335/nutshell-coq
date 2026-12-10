# firrtl2coq proof semantics

The parent repository pins firrtl2coq HEAD `2ee42d30bcf8ac18f9308cb87d6644168ac2b4da`. Its gitlink cannot record the two evaluator corrections in the current dirty submodule. `firrtl2coq-proof-semantics.patch` preserves those exact corrections without publishing changes to the third-party remote.

After initializing the pinned submodule, run from the repository root:

```sh
python3 verification/scripts/apply-firrtl2coq-proof-semantics.py
```

The script verifies HEAD, patch SHA and both full target-file hashes. An exact corrected tree returns `already_applied` without writes. An exact original tree must pass `git apply --check` before application; mixed states and unrelated changes in either target file are rejected. `--check-only` checks applicability without applying.

The UInt `Ucvt` correction zero-extends an unsigned value before signed conversion. Its analysis and corrected-ABI validation are in [the UInt cvt bug record](../reports/firrtl2coq-ucvt-uint-zero-extension.md). The disabled-memory writer correction checks enable/mask before requiring an active clock; see [the disabled-clock bug record](../reports/tool-disabled-memory-clock.md).

The companion JSON records the original/corrected hashes and both bug records. Patch application does not validate old compiled artifacts: rebuild the corrected library and dependent proof closure, then recursively kernel-check the actual endpoints. No generated NutCore AST, assumption or original assertion is rewritten by this patch.
