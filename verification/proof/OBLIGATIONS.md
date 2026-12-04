# NutShell assertion scope and source audit

This document is a source audit, not a certificate that the generated assertions
hold. No generated-model counterexample or Coq proof is claimed here. In
particular, known non-conformance paths mean that proving every original
assertion over the unchanged legal-trace domain may be impossible. Such failures
must be recorded and separated from the independently provable obligations;
they must not be hidden by extra assumptions, weakened statements, or admissions
presented as proofs.

## Source and execution boundary

The export uses `FormalSettings() ++ InOrderSettings()` and `NutCoreConfig()`:

- RV64, single-issue in-order frontend/backend; `IsRV32=false` and
  `EnableOutOfOrderExec=false` (`src/main/scala/top/Settings.scala`).
- I/D TLB enabled; I/D caches, L2 cache and prefetch disabled by FormalSettings.
- M and C enabled; M/S/U privilege modes; `MmodeOnly=false`.
- Reference configuration: `extensions="MCZicsrZifenceiSU"`,
  `fakeExtensions="A"`, `functions=Seq("Privileged", "TLB")`
  (`src/main/scala/nutcore/NutCore.scala:74`). Fake A only affects `misa`;
  it does not add atomic instruction execution semantics.
- The actual frontend assumption is at
  `src/main/scala/nutcore/frontend/Frontend.scala:135`: RVI, RVM, RVC,
  Zicsr restricted to `hasCSR`, or `RVPrivileged.trap_return` (MRET/SRET).
  It is guarded by `ibf.io.out.valid`. Zifencei is configured in the reference
  but not admitted by this assumption. WFI, SFENCE.VMA, nonexistent CSR
  addresses and arbitrary illegal instruction encodings are not admitted.
- `RVI` includes the completed RV64I helper classification. RVC retains the
  upstream helper domain: C.NOP/C.EBREAK are not explicitly classified there.
- The checker observes `RegNext(WBU.io.in.valid, false.B)`, instruction and
  sign-extended PC (`backend/seq/WBU.scala:103-107`). Do not replace this
  with an invented exception-filtered retirement event.
- `CheckerWithResult(checkMem=true)` uses its default `enableReg=false`.
  Its `regDelay` is therefore the identity; explicit RegNext in DUT wiring
  remains significant. Architectural, cycle, and combinational-iteration
  histories must remain separate.
- The DUT RF source overrides its x0 observation with zero (`RF.scala:37-40`).
  The reference sets next x0 to zero on valid execution
  (`riscv-spec-core/.../core/RiscvCore.scala:147`) and initializes RF to zero.
- Reset disables the source formal checks through Chisel-generated enable
  gates; this does not by itself settle the generated evaluator or establish
  that every register has passed through a reset edge.
- No bus-protocol or memory-consistency `assume` was found. Top-level
  imem/dmem/mmio and frontend (DMA) inputs cannot silently be treated as a
  well-behaved memory environment. Request/response pairing, response user
  preservation and absence of unsolicited responses need actual hypotheses
  already present in the original semantics, or must be recorded as missing.

The exact source revisions, source hashes, artifact hashes and semantics revision
belong in the generation manifest. Line locations here identify audited source
constructs, not immutable generated node numbers.

## Assumption-preservation boundary during lowering

FIRRTL can convert assumptions in submodules into assertions. The instruction
restriction lives in `Frontend_inorder`, not at the original NutCore top; such a
conversion would change the verification domain and is not acceptable here.

The export entry `src/main/scala/top/EmitNutCoreCoq.scala` explicitly supplies
`firrtl.transforms.formal.DontAssertSubmoduleAssumptionsAnnotation` together with
flattening annotations. This is a pipeline correctness requirement, not a new
assumption. The final low FIRRTL must retain the frontend condition as `assume`,
and the translator must preserve it in its assume metadata and legal-trace
predicate. A generated assertion that input instructions are always legal is
not an equivalent replacement for that legal-trace restriction.

A preliminary inspection of `verification/NutCore.lo.fir` found a flattened
NutCore top plus retained original module definitions (44 module declarations).
There were 202 textual assert commands and 2 textual assume commands: the 101
reachable source assertions and single frontend assumption are duplicated by
retained, unreachable original modules. Do not use the global text count as
the reachable-top obligation count. Enumerate the selected top instance graph
and bind the final enumeration to the final artifact hash. The translator may
also emit declarations for unreachable modules; these must be distinguished
from assertions instantiated at the actual top. This preliminary count is not
a final generation report.

## Source assertion families

Locations below are relative to the repository. `Checker.scala` means
`riscv-spec-core/src/main/scala/rvspeccore/checker/Checker.scala`.
Counts are the expected elaborated source family counts for this configuration;
optimization and instance reachability must be checked against the final model.

| Family | Source | Expected count | Required proof boundary |
| --- | --- | ---: | --- |
| General registers | Checker.scala:202-206 | 32 | Commit-enabled DUT bank equals reference next bank at the actual observation phase. |
| Commit PC | Checker.scala:209-211 | 1 | Delayed WBU PC equals reference current PC. |
| CSR table | Checker.scala:214-218 | 34 | Each actual paired CSR signal at commit, including aliases. |
| Exception events | Checker.scala:222-229 | 5 | Event valid, interrupt number, cause, exception PC and instruction; guard is either side valid. |
| PTW queue input spacing | Checker.scala:116-128 | 12 | On dtlb read, preceding cycle's three queue inputs are inactive/zero. |
| PTW addresses | Checker.scala:139-150 | 3 | Reference Anotherread[i] address equals queue[2-i] address when enabled. |
| Load queue observation | Checker.scala:166-171 | 2 | Address and width at reference read enable. |
| Store queue observation | Checker.scala:188-193 | 3 | Address, data and width at reference write enable. |
| TLB synchronization self-check | mem/EmbeddedTLB.scala:277-280 | 6 | Three delayed read-valid/address/data assertions per ITLB/DTLB instance. |
| ALU encoding self-check | backend/fu/ALU.scala:121-122 | 1 | Equality/inequality complement on the low two instruction bits. |
| Compressed alignment buffer | frontend/NaiveIBF.scala:57-59 | 1 | Reachability excludes flushIFU; not a tautology. |
| LSU atomic classification | backend/fu/UnpipelinedLSU.scala:167 | 1 | AMO/LR/SC classification cannot be simultaneously true. |

The checker families sum to 92. The listed instantiated DUT local families add
9, giving an expected reachable total of 101 before final artifact validation.
Cache, out-of-order backend, system, AXI adapter and simulator source assertions
are not automatically part of this selected NutCore configuration.

The CSR table contains 14 machine entries and 20 supervisor/protection entries
(`core/spec/instset/csr/CSR.scala:255-297`):

- M: misa, mvendorid, marchid, mimpid, mhartid, mstatus, mscratch, mtvec,
  mcounteren, mip, mie, mepc, mcause, mtval.
- S/protection: medeleg, mideleg, scounteren, scause, stvec, sepc, stval,
  sstatus, sie, sip, sscratch, satp, pmpcfg0-3, pmpaddr0-3.

The reference table aliases sstatus to mstatus, sie to mie, and sip to mip.
These are separate source comparisons even if their values share storage.
The checker does not compare internal privilege mode directly, and it checks
next PC indirectly at a later commit rather than comparing `io.result.pc`.
It also lacks several handshake checks: for example, load/store/PTW address
assertions do not first assert that the chosen queue output is valid.

## Independently approachable proof families

1. **ALU complement**: `isRVC = instr(1,0) =/= 3`; the asserted expression is
   `instr(1,0) === 3 || isRVC || !valid`. This is a Boolean tautology after
   successful concrete evaluation and the actual generated node equations.
2. **LSU classification**: `LSUOpType.isAMO = isAtom && !isLR && !isSC`
   (`backend/fu/LSU.scala:53-59`). This proves the local negation-disjunction
   without an ISA-level invariant once the generated expressions are linked.
3. **RF x0**: the DUT observation is hardwired zero; the reference initial and
   next x0 are zero. Requires actual reset/valid/hold history and observation
   transport, but not correctness of all other registers.
4. **Read-only identification CSRs**: mvendorid/marchid/mimpid/mhartid can use
   reset and hold invariants plus the actual comparison equations. Misa needs
   separate writable-model and mask auditing before treating it as constant.
5. **TLB read wiring**: address/data are directly assigned in s_memReadResp.
   However the original assertion guard is broader than that state; do not
   prove only the read-state special case and claim the original endpoint.

For the remaining RF/PC/CSR/memory families, use a joint cycle invariant for
pipeline phase, pending effects and architectural correspondence. Conditional
lemmas must expose and discharge their adapter premises on actual histories.

## Implementation issues and proof impact

All entries below are source findings/candidates. No generated-model trace or
Coq counterexample has yet been established by this audit.

### DUT and checker issues

- **N:E1 / exception-address truncation**: `backend/fu/CSR.scala:545-546`
  truncates the bad address to VAddrBits (39). `:579` then sign-extends that
  truncated value into mtval. For example, a misaligned address
  `0x0000200000000001` becomes `0x0000000000000001`. The reference exception
  update uses the full memory address (`ExceptionSupport.scala:210-215`).
  This is not a claim that CSR writes themselves cannot write all mtval bits.
- **N:E2 / physical address width**: `NutCore.scala:41` retains PAddrBits=32;
  the reference Sv39 walker forms addresses from 44-bit PPNs. PTW address,
  memory address and exception assertions are affected.
- **N:E3 / xRET permission**: CSR wen excludes jmp (`CSR.scala:476`),
  illegalInstr is gated by wen (`:626`), and MRET/SRET execute directly
  (`:664,:677`). `illegalEret` is still TODO (`:662`). Reference MRET/SRET
  checks current privilege and SRET TSR (`CSRSupport.scala:90-124`).
- **N:E4 / superpage alignment**: EmbeddedTLB's leaf path at `:338-367`
  does not reject nonzero low PPN fields. Reference IsSuperPage checks them
  (`LoadStore.scala:236-240`).
- **N:E5 / illegal PTE flags**: EmbeddedTLB checks `!V || (!R && W)` only
  inside the `!(R || X)` path (`:315-321`). X/W/R/V=1/1/0/1 enters the
  leaf branch, whose permission checks (`:341-344`) omit this rejection.
  The reference performs it first (`LoadStore.scala:277`).
- **TLB self-check overbroad response guard**: `EmbeddedTLB.scala:277`
  guards on any mem response fire, but `resultTLBWire.read.valid` is only
  asserted in s_memReadResp (`:304-311`). A/D update writes use s_write_pte
  (`:373-377`) and resp.ready is always true (`:395`). A write response can
  therefore trigger the read-valid assertion with read.valid=false.
- **NaiveIBF flush assertion**: `NaiveIBF.scala:37,57-59` describes a
  cross-line compressed-instruction/prediction case that needs flushIFU,
  then asserts it never occurs. Its unreachability requires evidence,
  especially with C/branches and unrestricted response user bits.
- **Supervisor interrupt masks**: `CSR.scala:334-338` explicitly leaves
  sieMask/sipMask independent of mideleg, with FIXME and old masked versions
  commented out. Compare the actual reference mask behavior before claiming
  the corresponding CSR/read-result obligations.

### Reference and synchronization issues

- **Interrupt support incomplete**: DUT event wiring includes interrupts
  (`CSR.scala:930-932`), while reference exception handling explicitly says
  it only handles synchronous exceptions (`ExceptionSupport.scala:153-157`).
  The current exported NutCore has no external interrupt input ports: actual
  FIRRTL ties mtip/meip/msip to zero. Arbitrary external IRQ traffic therefore
  is not a trigger in this model. Software-written pending bits remain a
  source-level candidate, but delivery and checker timing have not been proved
  reachable. See `../reports/assert6-82-known-design-obstacles.md` for the
  current configuration evidence and the conditional assert7 mapping.
- **C misaligned accesses**: CExtension's load/store paths (`:138-157`,
  `:267-287`) call memRead/memWrite without IBase's explicit alignment
  checking. Arbitrary base registers may expose exception mismatches.
- **CSR read-only behavior candidates**: reference CSRRC calls wen without
  justRead (`ZicsrExtension.scala:103-106`); CSRRSI tests the content of
  register indexed by zimm rather than zimm itself (`:124-131`). DUT justRead
  only covers set/seti (`CSR.scala:478`). These may produce non-conformance
  or shared bugs; distinguish ISA correctness from DUT/reference agreement.
- **ITLB observation incompleteness**: the checker creates ITLB input wiring,
  but uses only dtlb input to fill its three PTW queues. Anotherread[3..5]
  data remain DontCare (`Checker.scala:83-87`); inspect PageTableWalkIFetch
  and actual flattened wiring before asserting ITLB translation consistency.
- **Reference address validation incomplete**: AddrRSWLegal returns true
  (`LoadStore.scala:244-254`), so canonical Sv39 virtual-address validation
  is not implemented there.
- **Barrier semantics limited**: IBase FENCE and Zifencei FENCE.I are modeled
  as no-ops. FENCE is in the current I domain; this does not establish actual
  memory-ordering correctness. FENCE.I is outside the current frontend domain.

The five N:E findings match the NutShell cases described in the authors' paper,
section 5.2 / tables 6-7:
https://songfu1983.github.io/publications/JSA26.pdf . That publication supplies
case descriptions, not proof that every corresponding generated assertion is
reachable or fails under this exact export and semantics.

## Completion rules

- Preserve the exact generated theorem statement and legal-trace assumptions.
- Generated definitions and semantics must not be edited to make a proof pass.
- Only an original assertion's admission line may be replaced by its proved
  discharge invocation, as required by the task.
- A locally successful Boolean lemma is not a generated endpoint proof until
  node lookup, iteration phase, policy choices and top instance transport close.
- Keep each failed or incomplete endpoint visible and retain concrete bug
  evidence. An aggregate with open adapters or known counterexamples is not
  an all-assertions proof.
- Final evidence requires source-bound compilation, actual theorem assumption
  audits and kernel checking over the full selected dependency closure.
