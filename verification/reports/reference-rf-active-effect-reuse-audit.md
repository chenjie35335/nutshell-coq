# Reference RF active-effect reuse audit

This is a read-only source/theorem audit. It adds no Coq proof or compilation claim. The current target is RV64 with I/M/C and the retained privileged configuration, using the actual flattened LoCircuit model. The result below is a reuse plan, not an established RF refinement invariant.

## Reusable pieces and their precise limits

1. `processor-isa-proof/assets/same-reference/coq/RFWriteEffect.v` defines `RFNoWrite`, `RFWrite destination word`, `rf_bank := nat -> bits`, and `rf_apply_effect`. Its proved `rf_apply_effect_equal` transports pointwise bank equality through a common effect; `rf_apply_effect_no_write` preserves a bank whose zero entry is zero. **The implementation hardcodes `nseq 32 false` for x0.** Therefore this module is not an RV64 bank contract as-is. For nonzero indices the update algebra is width-independent, but an RV64 adapter must define the zero lane as 64 bits or parameterize XLEN and reprove the small algebraic lemmas. No arithmetic needs to be duplicated to do that.

2. In `riscv-mini-proof/formal/flat-low/staged-integration/RFReferenceWriteEffect.v`, the pure definitions `rf_reference_effect` and `rf_reference_fold_word` fold guarded/permitted writes in priority order. `rf_reference_fold_miss` proves a nonmatching lane holds; `rf_reference_fold_effect` equates the lane fold to application of the folded effect for a nonzero lane. These are the most useful proof bodies to reuse.

   Their exact interface uses **one common destination** for all stages: `guards permissions : nat -> bool`, `words : nat -> bits`, `destination index : nat`, `initial : bits`, and `count : nat`. The proof of `rf_reference_fold_effect` uses the common-destination property: if the last enabled stage misses a lane, all earlier stages miss too. It does not directly apply to an arbitrary list of writes with different destinations.

3. The same file's `rf_reference_effect_history` and `ReferenceBankGuardedCommit.v`'s `rf_reference_guarded_effect_history` prove the old 36-stage RF write fold over actual old histories. The guarded version only requires data/permission observations for stages whose guards are true. Both explicitly depend on old identifiers (`rd` at 3221, bank at `2177-index`), old `flat_statements`/`flat_memories`, `formal_value_iter`, a stable observation interval, and at least three iteration steps per stage. `rf_reference_low_adapt32` and `rf_reference_low_word` expose the RV32 low-word adaptation. `rf_reference_guarded_nonzero_effect_commit` additionally connects the 36-stage result and active bit to the old commit observation.

   These are source inventory proofs, **not directly instantiable LoCircuit theorems for this target**. They need a proved embedding/step adapter or extraction of their pure fold logic followed by actual-view certificates. The literal stage count, old IDs, 32-bit adaptation, stable interval, and evaluator semantics must not be copied as assumptions into the final target theorem.

4. The fixed-reference skill's `ReferenceInstructionCoverage` covers its original 37-class legal domain (48 table rows). It does not establish RV64 I/M/C/privileged decoder coverage here. A guarded RF fold can avoid inactive data branches for one proven class, but cannot enlarge decoder coverage by itself.

## Existing target proofs that can be used immediately

- `ReferenceRFSharedMetadata` covers exactly x1..x31 and distinguishes current storage, current-input port, architectural next-output port, and checker next alias.
- `ReferenceRFSharedASTCertificates.lane_statement_member`, `ReferenceRFSharedRegisterView.lane_next_driver`, `lane_current_two_views`, and `lane_current_width` give actual AST/driver/carry facts for every nonzero lane. Reuse these for the physical register wrapper rather than repeating 31 declaration proofs.
- `ReferenceRFSharedTypeCertificates.lane_types` proves actual types for the valid-mux output, active branch, hold branch, current input, and next output. These types are sufficient to select the active branch just as `ReferenceRFSharedInvalidHold.lane_invalid_port` selects the hold branch.
- `ReferenceRFSharedInvalidHold` already proves invalid-commit hold, reset-qualified physical-next hold, and three-view current carry. It does not yet characterize the active branch.
- `ReferenceADDBareArchitecturalContract.reference_add_bare_current_rf` proves numeric x1 checker-next equals the 64-bit sum of actual reference x2/x3 under instruction `3211443` (ADD x1,x2,x3), valid=true, actual SATP Bare, and successful evaluation. The M-mode counterpart is `ReferenceADDArchitecturalContract.reference_add_mmode_current_rf`. Neither is an all-rd or all-register update theorem.
- `ReferenceADDSelectedOutput.reference_add_input_selected_output` selects x1 checker output as fit64 of node33903, given the same concrete instruction, valid/fetch acceptance and explicit rd type/value. Its view wrappers discharge some of those local assumptions. It supplies one selected data path, not a general write-enable/destination summary.
- `ReferenceRFHoldCycles.reference_add_x2_x3_hold_three_views` and the architectural hold wrappers only cover x2/x3 under the fixed ADD conditions. They do not show that every non-destination register holds for every instruction.

All target declarations above were inspected as source. Their build status remains governed by the existing per-module reports; this audit did not rebuild them.

## Actual source structure changes the destination interface

`riscv-spec-core/src/main/scala/rvspeccore/core/RiscvCore.scala` initializes `next := now`, executes the configured I, C, M, privileged, Zicsr and Zifencei bodies inside `when(io.valid)`, then forces `next.reg(0) := 0`. It exposes a state transformer, not a single common architectural `wen/rd/data` output.

- I and M mostly assign `next.reg(rd)`; RV64 word operations and loads include their own 32-to-64 or load-width adaptation.
- C uses several destination forms: `rd`, `cat01(rdP)` (x8..x15), and direct x1 for link instructions. Therefore **do not assume the old common decoded rd is the destination of every C write**. `CExtension.scala` explicitly writes direct x1 for C.JAL/C.JALR and compact-register destinations for compressed loads/ALU operations.
- Zicsr writes are inside CSR access/permission conditions; rd=0 suppression and actual CSR-read data must be reflected. Privileged instructions also change PC/CSR state and their handling cannot be replaced by an arbitrary `wen` supplied by the caller.
- Fetch translation can replace the incoming instruction by a NOP (`resultStatus=false`); the active RF effect is then the transformed internal instruction's effect. The existing Bare/M-mode ADD contracts account for their accepted-fetch cases, not every translation fault.
- `tryRaiseException()` invokes event/PC/CSR updates; a search of `ExceptionSupport.scala` found no `next.reg` assignment there. This is not a proof that all exceptional instruction paths suppress writes: individual instruction and memory-access guards still need their actual certificates.

A safe generic starting point is an ordered list of guarded writes, each carrying its own effective destination and 64-bit data, applied to the bank. To collapse that list to a single `(wen,rd,data)` effect, prove either decoder disjointness/priority and one effective writer for the selected class, or equality of all enabled destinations. Do not silently reuse the old single-destination fold across compressed forms.

## Minimal next actual binding obligations

1. **Active outer shell, all lanes.** Parameterize the existing five-edge invalid path by the valid branch. For lane x1 the exact actual shell is:
   - node14782 at statement51071 is the active value (a mux with guard15276 and children15386/15385);
   - node14612 at statement51623 selects active14782/hold14781 under valid9772;
   - node10237 at statement51718 aliases14612;
   - next port9912 at statement54028 aliases10237;
   - checker port9113 at statement54455 aliases9912.
   The all-lane metadata and proved types already identify the corresponding nodes. A generic `valid=true -> next_output = fit64(active_value_node)` wrapper can be proved without ISA assumptions, but must not be presented as the effect theorem itself.

2. **Extract active write mux metadata from actual AST.** For each lane, certify the ordered active fold's guard, destination comparison, optional permission condition, data source, prior lane, and widths. Reuse pure fold induction; instantiate symbolic data words only after proving actual view node equations and types. The current 7298-node type cone does not establish the values of these active branches.

3. **Family destination/data contracts.** First generalize the existing ADD path from fixed x1/x2/x3 to arbitrary legal register indices and show all other lanes preserve the initial bank. Reuse bitvector ADD arithmetic; prove the new decoder/read/write binding. Then add I families, M, C destination forms and Zicsr permission/data cases, retaining the actual later-assignment priority.

4. **Physical wrapper.** Apply `lane_next_driver`, actual reset mux semantics, and `lane_current_two_views` to the next-output effect. Current storage, architectural next output, and physical next_registers remain distinct; reset is an explicit branch. Architectural x0 is separately forced to 64-bit zero on a valid step.

5. **Joint invariant connection.** Only after the actual effect is characterized should `rf_apply_effect_equal`-style algebra connect DUT and reference banks under a common proved effect. The checker compares DUT physical RF with reference architectural next, not automatically reference current. Instruction ordering, data correspondence and exception/CSR alignment remain required.

This plan reuses the existing generic effect algebra and actual register infrastructure while keeping the I/M/C/privileged scope open. It does not claim that the old RV32 36-stage decoder/write proof already covers that scope.
