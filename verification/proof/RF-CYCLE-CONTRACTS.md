# Concrete RF cycle contracts

The RF bank is the actual `RegFile.rf` vector instantiated by ISU. ISU.scala:83
writes `io.wb.rfData[63:0]` at `io.wb.rfDest` when `io.wb.rfWen`. The flattened
register connection also selects its hard-zero reset node when ISU reset is
asserted. Architectural x0 is a separate hard-zero observation; the underlying
physical `rf_0` register can be written.

`reports/rf-contracts.json` binds all 32 physical registers and their unique
connections to the corrected generated AST. For x1, the physical register is
45963, declaration 16267, connection 16673, clock 8145, reset 8144, write enable
8029, destination 8027 and write data 8025. Actual node 46080 selects destination
1, node 45961 applies write enable, and node 45962 supplies zero on reset.
Checker x1 is 8598 and reference next-x1 is 9113. These bindings alone do not
establish their equality.

The shared skill's `RegisterInvariants`/`StagedRegisterHold` implement a different
HiF/staged evaluator, so their theorems cannot be directly instantiated for this
LoFormalCircuit runner. The new generic modules preserve the same frame/hold
proof structure while proving facts about this actual runner. Existing local
expression locality, settlement frames and `dut_fit_at_width` are reused.

- `LoRFRegisterFacts` derives a real edge snapshot containing initialization,
  settlement, register drivers and final reset/fit for one actual output state.
  It proves reset/fit append and frame facts and the exact inactive-self-reset
  final fit policy. Active reset behavior is unchanged.
- `LoRFInitializationFacts` proves append/frame and the transfer of a physical
  register from `previous.next_registers` into both initialization stores.
- `RFContracts.rf1_actual_edge_driver` establishes the actual x1 next-state
  driver equation from successful evaluation, including final UInt64 fitting.
- `RFStateContracts.rf1_current_from_previous_edge` establishes actual x1
  current-state transfer from a previous root state's next-register map.
- `RFWriteCone` proves the real five-node write cone holds x1 when reset and
  write enable are inactive, retaining explicit type/width adapter premises.
- `RFHoldCycles` connects those premises to actual successful evaluation. The
  previous x1 next-register word must have width 64; this is a state wellformedness
  invariant, not RF correspondence or an assumed checker comparison.
- `RFWidthContracts` derives that width from an actual successful edge.
  `RFConsecutiveCycles.rf1_two_real_cycles_hold` consequently proves the physical
  x1 hold across two real evaluator steps without a separate width premise.

All nine RF modules compile, and the aggregate theorem prints `Closed under
the global context`. Recursive `coqchk NutProof.RFConsecutiveCycles` passed (exit 0), covering the
original nine hold/edge modules and their full dependencies.

Compiled results and assumption audits are recorded in `reports/rf-*-compile.log`.
These contracts cover x1 first. They do not yet close the 31 ordinary original RF
assertions, connect ADD/ADDI writeback retirement to the reference effect, or
establish an all-bank architectural invariant. The raw register driver and
reference RF correspondence are distinct obligations.

## Enabled x1 write extension

`RFEnabledWriteCone.rf1_enabled_write_value` proves the actual five-node write
selection. `RFWriteCycles.rf1_enabled_cycle_writes` derives its equations and
all type facts from one actual successful evaluator snapshot. If reset is zero,
write enable is nonzero and destination is the actual UInt5 encoding of 1, the
actual next physical x1 equals `fit UInt64(current wbdata8025)`. It requires no
previous-state width or RF correspondence hypothesis. Both new modules compile
and print Closed; their final recursive aggregate coverage is tracked separately.
