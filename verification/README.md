# NutShell assertion proofs

This work targets the synchronized, single-issue RV64 NutCore selected by
`FormalSettings ++ InOrderSettings`. I/D/L2 caches and prefetch are disabled;
I/D TLBs remain enabled. The instruction assumption admits I/M/C, the existing
CSR-address whitelist, and MRET/SRET. It is not a no-exception configuration.

The goal is to account for all original generated assertions without changing
their statements. Stage one requires RV64 I and M coverage; C completion is
deferred. Explicit conditional proofs are accepted for stage-one delivery, with
their restrictions and excluded mismatch cases recorded separately. They do
not discharge the unrestricted original proposition. **Stage one is not yet
complete.**
Known DUT/reference mismatches and incomplete evaluator support are recorded in
[proof/OBLIGATIONS.md](proof/OBLIGATIONS.md) and
[proof/INVALID-SEMANTICS-PLAN.md](proof/INVALID-SEMANTICS-PLAN.md).

The UInt-to-SInt `cvt` semantic bug has been corrected in firrtl2coq.
The universal operator regression passed compilation and full recursive kernel
checking. **Corrected-ABI original assertion completions: 8/101; 93 remain.**
Assertions 40–43, 77, 94, 98 and 99 were rebuilt from 52 proof sources without
reusing old proof .vo files, recursively checked, independently rehashed, and
integrated through a byte-identical private copy of NutCore.v. The 93 original
admissions remain. Historical results from the previous ABI are not used as
current certified evidence. The corrected-ABI inventory contains kernel-checked
endpoints for 80 distinct assertion numbers at their explicit scopes: 8 original
assertions and 72 conditional or scoped endpoints. This inventory is separate
from stage acceptance. In particular, all 31 GPR endpoints now include the seven
ordinary load formats, but their unified 65-IM scope and AUIPC/JAL/JALR joint
PC/RF coverage remain incomplete; inherited restrictions are not claimed minimal.
The [all-65 local RF component](reports/im-all65-joint-rf-local-kernel-status.json)
has now passed full recursive kernel checking and 6,388 artifact hash checks.
It proves initialization and actual single-step RF preservation assuming the
preceding joint invariant. Whole-run PC/frontier maintenance remains open, so
this result adds no original or stage assertion completions.
The current stage acceptance count is **8 unconditional originals plus 38 certified conditional endpoints,
46 distinct assertions out of 101**: 25 endpoints need only the IM domain
(9, 11–22, 25–30, 34–38 and 44); 6–8, 10, 23, 24, 31–33, 39, 78 and 81 use the user-requested
IM/no-effective-exception/zero-external-IRQ boundary. Assertion 101 uses an
additional exact local IBF control protocol, with a kernel-checked local iff
characterization; this does not certify reachability of its excluded corner. Assertions 78 and 81 now use that same user boundary: their old extra global capture, trap-window and reference-safety supports are derived internally. Historical scoped evidence is retained. Full IM coverage is incomplete. The conditional endpoints and their
actual conditions are listed in [the stage endpoint record](reports/stage-conditional-endpoints.json).
The [IM coverage record](reports/stage-imc-coverage.json) retains its historical
filename; C is not a stage-one requirement. Compiler-only new endpoints are not
included in the certified count. The [mismatch register](reports/stage-mismatch-register.json)
distinguishes source/local evidence from full reachable counterexamples.

See the [cvt bug record](reports/firrtl2coq-ucvt-uint-zero-extension.md),
[corrected-ABI audit](reports/ucvt-fixed-original-eight-root-audit.json),
[central status](reports/assertion-resolution-status.json), and
[assumption scope audit](reports/assumption-scope-audit.json).

Current priority is general-register assertions 46–76, CSR assertions 11–44,
and memory assertions 78–82. Further TLB proof work is paused at the user's
request; existing TLB sources and completed validation are retained. Auxiliary and conditional transport lemmas are not
included in these counts. The four CSR ID
proofs cover actual initialization, delayed observations and arbitrary successful
execution histories; see [their validation report](reports/csr-id-original-assertions-status.json).
Generated proof-call integration is tracked separately in
[the integration report](reports/csr-id-generated-integration-status.json).
Source-level design candidates and their evidence limits are mapped in
[the 6–82 audit](reports/assert6-82-known-design-obstacles.md).

## Reproduction

On this host, use the independently installed switch at
`/home/chensj/.opam/nutshell-proof`. Its requested package versions are OCaml
4.14.2, Coq 8.20.1, MathComp 1.19.0, and Dune 3.17.2, plus Zarith.
Run commands from the repository root through the environment wrapper:

```sh
sh verification/scripts/with-proof-env.sh coqc --version
sh verification/scripts/with-proof-env.sh make -C verification tool
sh verification/scripts/with-proof-env.sh make -C verification original-endpoints JOBS=1
```

The wrapper selects this switch explicitly and clears inherited Coq/OCaml
library overrides. Installing the switch does not validate the proof sources;
the build and kernel checks below still need to succeed.

After a recursive kernel check passes, independently recheck the report's
source and compiled artifact hashes with the repository audit script:

```sh
python3 verification/scripts/audit-kernel-artifacts.py KERNEL_REPORT.json AUDIT_REPORT.json
```

This rejects incomplete or nonrecursive reports, disabled kernel checking and
changed artifacts. It verifies an existing kernel result; it does not run
`coqchk` or increase either assertion completion count.
The [current artifact revalidation](reports/stage-conditional-artifact-revalidation-current.json)
records the 12 previously passed recursive kernel reports supporting all 38
accepted conditional endpoints. The eight unconditional originals are tracked
separately; this artifact audit does not change their count.

All 18 endpoint modules supporting these same 46 accepted assertions also
passed one unified full recursive kernel check under the immutable v81
catalogue: [kernel report](reports/stage-accepted-46-unified-v81-retry2-kernel-validation.json)
and [independent artifact audit](reports/stage-accepted-46-unified-v81-retry2-kernel-artifact-audit.json).
The successful check took 3,719 seconds; the audit checked 3,844 artifact hashes.
The earlier host-memory-pressure stop is retained as a separate result.
This revalidation adds no assertions and does not close the remaining
whole-run GPR/PC invariant.

`original-endpoints` builds the dependency closure of the eight currently
implemented original assertions. CSR ID assertions 40–43 live in separate
`CSRIdAssertion40.v` through `CSRIdAssertion43.v` files so their type certificates
and final proofs can compile concurrently after shared dependencies finish.
`OriginalCSRIdAssertions.v` preserves the original public names as aliases.
The generated model and assertion statements are unchanged by this split.

`execution-prefix` restores the initial-settlement prefix and its checkpoint
dependencies using the same parallel build. `execution-completion` builds the
static guards and composition bridge needed after the final checkpoint. Both
execution targets use a 256 MiB stack for the large generated lists.
Checkpoint advancement remains
sequential because each segment consumes the preceding segment's state.
The advancement, compaction, and finish scripts accept `--memory-gib` and
`--timeout` (seconds), retaining defaults of 12 GiB and 600 seconds. Current proof compilation uses `scripts/proof-memory-budget.py`: admission
reserves memory per process, preserves 2.5% host headroom below the 75% ceiling,
and caps each process address space at 32 GiB. Do not increase this cap.
The active isolated-extension build scripts apply this gate automatically.
Legacy Makefile commands are not a substitute for the gate; the serial example
above only selects the dependency closure. Limits are recorded in build reports.
Before resuming, check the last compiled compact checkpoint and supply matching
`--start` and `--consumed` values; the finish script's defaults do not establish
that its starting checkpoint exists. A finished initial-settlement prefix alone
does not prove a complete run or an assertion.

The ongoing misa work has a separate `misa-local` target for its dependency
closure and recursive kernel checks. These local certificates and cycle
contracts do not discharge original assertion 44. Their checked scope and
remaining architectural correspondence obligations are recorded in
[the local validation report](reports/misa-local-validation.json) and
[the write-scope audit](reports/misa-write-scope.md).

The `mtval-local` target builds and kernel-checks the local DUT/reference
address candidate and the DUT delayed-observation contracts. These retain
explicit frontier/edge premises; they do not establish a reachable violation
of assertion 31. See [the scope record](reports/mtval-write-scope.md).

The `firrtl2coq` checkout comes from the requested `lyc-fix-prop` branch.
Local tool corrections are recorded separately under `proof/tool-*.md`.

```sh
mill --no-server chiselModule.runMain top.EmitNutCoreCoq
cd verification/firrtl2coq
coq_makefile -f _CoqProject -o Makefile
make -j4 src/Extract.vo src/LoFormalVerification.vo src/LoFormalExecutionFacts.vo
cd src/ocaml
dune build bin/main_lo.exe
cd ../../../..
python3 verification/scripts/generate.py
python3 verification/scripts/check-generated.py
```

The exporter explicitly preserves submodule assumptions and flattens the top.
Unreachable original modules left behind by FIRRTL Flatten are omitted only
after checking that the resulting top contains no instances. The resulting
top has 101 assertions and one assumption. None are silently dropped.

`NutCore.v` is generator output. `baseline/NutCore.v.gz` preserves the exact
unproved baseline. The only permitted later edits to `NutCore.v` are replacing
an assertion's single `Admitted.` line with its proof invocation. The checker
script enforces this restriction. `proof/NutCoreModel.v` is the byte-identical
definition prefix, allowing proofs to avoid importing admitted endpoints.

`reports/generation.json` binds revisions, source changes, model hashes, source
locations, and all obligations. Counts are coverage inventories, not proof
certificates. Successful compilation of the definition prefix likewise does
not prove an assertion or establish that the modeled circuit can execute.

The LoCircuit path uses its explicit forced-reset/zero initialization policy.
The new LoFormalCircuit API quantifies invalid values by cycle, instance and
expression site; generation uses `main_lo --formal`. A failed run or a fixed
zero choice must not be used to claim ISA consistency. The generated small-circuit
counterexample regression (`scripts/test-formal-generator.py`) checks this policy
through the actual generator and kernel.

[CSRReplayCertifiedArchivedRuns](proof/CSRReplayCertifiedArchivedRuns.v) now
certifies successful original `generated_lo_run` executions for the exact
software-interrupt and mstatus-SRET input archives, together with the final
root register/memory width invariant. The proofs discharge the complete
initialization and cycle evaluator, including all 15 memory updates; see
[the recursive kernel report](reports/csr-replay-certified-archived-runs-kernel-validation.json).
All 52 candidate snapshots now have kernel-checked full model-equation
certificates; see [the all-phase report](reports/candidate-all-phases-kernel-validation.json).
The register driver transport and actual connection coverage have also passed
[recursive kernel checking](reports/csr-replay-register-target-kernel-validation.json).
The complete 25-cycle numeric inductions now also pass recursive kernel
checking for both [software interrupt](reports/rf-certified-numeric-trace-kernel-validation.json)
and [SRET](reports/sret-certified-numeric-trace-kernel-validation.json). They
connect every actual register and memory commit to the next candidate snapshot.
The final [original76 package](proof/CSRReplayRFRunCounterexample.v), combining
original runner success, original `lo_assumptions_along`, and final assertion
failure, is recursively kernel-certified through an audit of all 293 artifacts in its
[dependency closure](reports/rf-run-counterexample-recursive-coverage.json).
The same execution also gives certified failures of original23/32/33; see
[the recursive report](reports/additional-csr-rf-23-32-33-kernel-validation.json).
The [original39 package](proof/CSRReplaySretRunCounterexample.v) also passes its
dedicated [full recursive kernel check](reports/sret-run-counterexample-large-stack-kernel-validation.json).
The current resolution count is 8 valid assertions and 8 previously certified failures;
see [the status inventory](reports/assertion-resolution-status.json).
Original admissions are retained. The exact certified
components and remaining validation are listed in the
[software-interrupt proof-status record](reports/rf-software-interrupt-proof-status.json).

Existing riscv-mini execution proofs
use another evaluator; arithmetic facts can transfer, but execution histories
need a proved adapter.

Current work prioritizes positive proofs with explicit proof-side support
domains. Failure cases remain documented, but no new concrete counterexample
traces or counterexample proofs are generated. Conditional results and original
unconditional assertion proofs are counted separately; see the
[support-domain and failure-record policy](reports/proof-support-and-failure-policy.md).

The [mstatus SD history invariant](proof/MstatusSDHistory.v) has compiled for
arbitrary successful original runs and initialized execution prefixes, with no
additional software-domain assumptions. It covers arbitrary CSR write data,
trap, all three xRET branches, reset and hold. Its
[validation record](reports/mstatus-sd-history-validation.json) records the
passed full recursive kernel check. This auxiliary invariant does not count
as an additional original assertion proof.
