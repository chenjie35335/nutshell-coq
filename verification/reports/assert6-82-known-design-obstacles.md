# Assert 6–82: known design obstacles and evidence level

This is a local source/history/document audit. No network access, compilation,
processor/reference edits, or new counterexample execution was performed.
The labels N:E1–N:E5 are inherited from the repository's
`verification/proof/OBLIGATIONS.md` attribution to the Chirvformal paper; this
pass does not independently re-read or verify the publication.

## What is actually established

- **No complete reachable counterexample to an original assertion 6–82 was
  found in the inspected local reports/proof documents.** This is not evidence
  that those assertions hold or that the design has no bugs.
- The N:E source patterns below remain in the current processor and are
  distinguishable from ordinary missing proof adapters.
- `TLB-READ-AUDIT.md` contains checked projected failures and a conditional
  complete-evaluator failure of original **assertion 2**, not a legal full-run
  counterexample, and not a counterexample within 6–82.
- `export-annotations.md` records a repaired exporter wiring defect. The
  73-path restored RF/CSR/Event wiring audit is connectivity evidence, not an
  architectural proof. This is explicitly distinct from the paper's processor
  bugs and should not be reverted as if it were one of them.

## Local history and the earlier request to restore paper bugs

Current HEAD is `8874a9b0374d3213f2987f3a3f9e65d4cc4fe205` (`nut-proof`).
Local reflog records the branch creation from `ae050e8` and the `8874a9b` proof
commit; no separate restore/revert entry was found. `git diff ae050e8 HEAD --`
for `CSR.scala`, `EmbeddedTLB.scala`, and `NutCore.scala` is empty, and these
processor files have no current working-tree changes. The proof commit changes
frontend instruction scope and exporter/proof artifacts; it does not repair
or restore those three processor files.

Thus the reliable statement is **the audited bug-shaped implementations are
still present, and no dedicated restoration edit was found in this local
history**, not “a restoration was performed” or “every paper bug was checked.”
Related historical fixes must not be confused with these cases:

- `9904521` and `b809e8a` add ordinary CSR address/privilege checks; inspection of
  their diffs does not show an xRET privilege/TSR repair. Current `wen` still
  excludes jump operations and `illegalEret` is TODO.
- `84f9970` fixes an older backend bad-address datapath in `noop` sources; its
  commit subject alone does not establish that current 39-bit truncation is fixed.
- The local reference submodule moved from `d826f38` to `f5d56d2` with message
  `feat: assumehelper fix for I-base`. This is not evidence of a processor bug
  restoration.

## Paper-labelled source candidates mapped to this priority range

The first column is the strongest local evidence, not a completed refutation.
“Direct” identifies the checker field expected to expose the discrepancy;
“downstream” identifies plausible consequences requiring an execution proof.

| Candidate / evidence | Current local evidence | Most direct assertions in 6–82 | Downstream / missing evidence |
|---|---|---|---|
| N:E1, confirmed source/flat truncation | `CSR.scala:545–546` declares bad-address wires at VAddrBits=39; `:579` sign-extends the truncated misalignment address into mtval. Actual FIRRTL:21377 is `bits(lsuAddr,38,0)`, then :21381 reconstructs its sign extension. Reference `ExceptionSupport.scala:210–215` uses full `mem.write.addr` / `mem.read.addr`. | **31 mtval**; **24 stval** for page-fault tval paths needs its own trap-routing analysis. | Example local arithmetic: `0x0000200000000001` becomes `1` on DUT truncation. Need legal instruction trace, operand construction, actual exception cause, and checker timing. Event equality need not fail just because tval differs. |
| N:E2, width/config mismatch candidate | `NutCore.scala:41` sets PAddrBits=32. Reference `LoadStore.scala:267–274` constructs PTW addresses from 44-bit SATP PPN; no global PPN restriction has been established. | **78 store address**, **81 load address** after translation. | PTW address assertions83–85 are outside this range. Page-fault/event/PC and CSR consequences may affect6–10,24–25,27,31–33,45 but are not automatic. Need actual width routing and reachable translation requests, not just parameter comparison. |
| N:E3, confirmed source permission omission candidate | `CSR.scala:476,626,662–687`: jump excluded from wen, illegalInstr gated by wen, illegalEret TODO, MRET/SRET updates unconditional on current permission once valid. Reference `CSRSupport.scala:90–124` checks M mode for MRET and S privilege/TSR for SRET. | **6 event.valid**, **8 cause**, **23/39 mstatus**; **9/10** event PC/instruction when an event occurs. | Illegal-return trap effects can affect25/27 and31–33, later45 PC. Need reachability of U/S or TSR state and permission-violating xRET through the existing trap_return assumption. No new M-mode assumption may replace this obligation. |
| N:E4, confirmed source superpage-check omission candidate | `EmbeddedTLB.scala:338–367` leaf/refill path has no low-PPN-zero rejection; reference `LoadStore.scala:236–240` checks `(maskPPN(level) & ppn) != 0`. | **6/8** page-fault event; **78/81** memory addresses on divergent translation. | Trap CSR/PC effects24–25,27,31–33,45 require actual event propagation. Need a legal reachable page walk with misaligned superpage PPN. |
| N:E5, confirmed source PTE-flag ordering discrepancy | `EmbeddedTLB.scala:315–321` checks `!V || (!R && W)` inside the non-leaf `!(R||X)` branch. For V=1,R=0,W=1,X=1, leaf branch checks at341–344 omit that rejection. Reference `LoadStore.scala:277` rejects the combination before leaf processing. | **6/8** page-fault event; potentially **78/81** if DUT performs a memory operation reference rejects. | Need permission/mode/status and actual memory response values plus the complete legal-run/checker phase. This is not a proved full-core counterexample. |

## Additional locally verified reference/synchronization concerns

### Interrupts: external-input trigger excluded; CSR-induced delivery unproved

The current export instantiates `new NutCore`, not system.NutShell
(`EmitNutCoreCoq.scala:13`). The selected top has no mtip/meip/msip input ports.
Actual FIRRTL:20433,20439,20445 makes `backend_exu_csr_msip`, `mtip`, and `meip`
constant zero. Their BoringUtils sources occur in `system/NutShell.scala`,
which is outside this exported top. Consequently **an arbitrary external
interrupt input is not an available counterexample trigger for this model**.
This is a wiring/configuration fact, not an added assume.

The DUT can still have a separate source-level software-pending candidate:
`CSR.scala:487–493` writes mipReg through masks0x77f/0x222, and `:600–609`
combines mipReg with mie and privilege/global-enable gating. The frontend
assumption permits CSR accesses from the existing table, including mip, mie,
mstatus and mtvec; it does not force them to zero. `mie` and `mtvec` initialize
to zero in the source and are ordinarily writable. Privilege is updated by
reset/trap/xRET. **No complete reachable sequence establishing a delivered
software-pending interrupt, mie/global enable, target PC and checker timing
was found or proved here.** For example bit3 is included in the mip0x77f
mask, but merely observing a writable pending bit does not prove delivery.

If such delivery is established, reference behavior remains relevant:
`CSR.scala:930–934` gives the DUT a delayed event valid from raiseIntr or
raiseException. The reference initializes its event bundle to zero
(`RiscvCore.scala:114`) and no active assignment to `event.intrNO` was found;
`ExceptionSupport.scala:149` is commented out and153–157 explicitly discuss
only synchronous exceptions. **Assert7 intrNO** is then the most direct
candidate, with **6 valid / 8 cause** as additional possibilities. Assertions9/10
compare event PC/instruction under the either-event-valid guard. This is a
conditional source candidate, not a current assertion failure or a claim that
interrupt delivery is reachable. It does not refute ID constants40–43.

### Compressed unaligned memory operations: 6/8, 78–82, and load destinations

`CExtension.scala:138–157,267–287` calls memRead/memWrite for compressed loads
and stores without IBase's explicit alignment test. `LoadStore.scala:47–105`
handles translation and data selection, but does not supply a hidden alignment
check. In contrast, `UnpipelinedLSU.scala:379,429–430` suppresses the request and
raises misalignment based on actual address alignment. The alignment assumptions
at433–434 are comments, not active restrictions.

Most direct candidates are **6/8**, with trap CSRs **31/32/33** (and delegated
fields as applicable), and memory comparison **78–82** because the reference
may request an access when the DUT suppresses it. A load's destination may also
affect **46–76**; that is a consequence to prove, not a bank-wide counterexample.
Compressed immediate alignment does not force an arbitrary base register to be
aligned. Need a complete legal trace reaching an unaligned base and actual
checker queue behavior.

### CSR read-only / immediate behavior: distinguish shared bugs from mismatch

`ZicsrExtension.scala:67–80` defines `wen` as an exception-producing helper
whose Boolean result is **isIllegalWrite**, not a simple write-enable and not
the full illegal-access predicate. `justRead` changes the read-only-address
check; it does **not** suppress writes to ordinary writable CSRs. Therefore
`now.reg(zimm)==0` cannot be used to claim that CSRRSI silently skips an mscratch
write.

- CSRRC/CSRRCI call `wen(csrAddr)` with default `justRead=false`, even with
  zero source. DUT `CSR.scala:478` also only recognizes set/seti as justRead.
  This is a **shared source-level ISA-conformance concern**, not established
  DUT/reference divergence. The four ID CSRs can still remain zero on both sides.
- CSRRSI reference justRead tests `now.reg(rs1)==0` at124–131 rather than zimm.
  The DUT also uses register contents: `RVZicsr.scala:35` decodes CSRRSI as
  InstrI; `IDU.scala:50` maps InstrI src1 to reg; `ISU.scala:64–67` selects
  GPR/forwarded data; CSR.scala:478 tests that src1 for seti. Both use the
  instruction zimm for write-data construction. This is again a **shared
  source-level concern**, subject to operand alignment, not a demonstrated
  mismatch between the two sides.
- The reference helper separately raises an exception for illegal privilege but
  returns only isIllegalWrite. Any proposed divergence for privilege-invalid
  writable CSR accesses must inspect subsequent exception override priority;
  a source call to csrWrite alone is insufficient evidence.

If a real mismatch is established, affected fields would be **6/8**, trap CSR
fields, **45**, and destination RF **46–76**. There is currently no reason to
mark40–43 disproved on this evidence or to invent a weaker CSR assume domain.

## Proof gaps that are not design counterexamples

The unresolved pipeline/RF/CSR/PC joint invariant, operand correspondence,
commit timing, successful-run nonvacuity certificate, and memory queue/response
environment are proof obligations. They are not counterexamples by themselves.
Likewise, a Coq stack overflow, a rejected generic cone checker, or an incomplete
kernel check is a tooling/proof issue, not evidence that the processor violates
an original assertion.

For prioritized6–82, continue independent ID and structural transport proofs
while isolating actual candidate triggers. A full contradiction claim must
supply a successful original run from its real Initial state, original
`lo_assumptions_along`, the correct observation phase, and a failing original
assertion. None of the source findings above supplies all those components.

## Snapshot hashes

- `src/main/scala/nutcore/backend/fu/CSR.scala`: `bc89374a196570f374bf71cb7842e087b54a8a079d0b930b7c5f3e3cc9e4613d`
- `src/main/scala/nutcore/mem/EmbeddedTLB.scala`: `153e1787cd1c64974b5806421379bdfa6dd470f4cf405df9efee6765f93f00db`
- `src/main/scala/nutcore/NutCore.scala`: `4475481ae0c87dc6e562ece76525fd3e4a8121d82a7cb6643460b424c7f7ffff`
- `riscv-spec-core/src/main/scala/rvspeccore/core/spec/instset/csr/ExceptionSupport.scala`: `da72e52cb6210c4ea2e2239e444e523fca501637906bfbf16caf2ac94162dae9`
- `riscv-spec-core/src/main/scala/rvspeccore/core/spec/instset/ZicsrExtension.scala`: `16bd7747ad30eef6340052bc675380c6a62b79413afd7218ebd15fe2ac2a25f0`
- `riscv-spec-core/src/main/scala/rvspeccore/core/tool/LoadStore.scala`: `43fc90b9b770c02c42f313d7b622e1ede7c8a5f0024098fe287c2c0b26499848`
- `verification/NutCore.lo.fir`: `e66e46cb339a66abf2ba46b3e7da1aacf00da0c1ee2f7b3e86d5ed8aba2369a4`
