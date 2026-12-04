# General forwarding/writeback contract audit

Read-only source and actual-flat-AST audit. No compilation or proof/design
changes. This proposes data-transport contracts, not ISA correctness. Scope is
current I/M/C plus the existing privileged domain; no A-extension claim.

## Main boundary: EX forwarding is only ALU or LSU

`EXU.scala:126` implements
`forward.rfData = Mux(alu.io.out.fire, aluOut, lsuOut)`.
It does not select MDU, CSR or MOU results. Accordingly an unconditional
“All supported FU EX-forward value equals next WB data” theorem is not the
right contract. This is not itself a processor bug: `ISU.scala:44,50–53`
explicitly disables EX forwarding for FU types other than ALU/LSU.

`FuType` encoding in `Decode.scala:58–62`: ALU0, LSU1, MDU2, CSR3, MOU4.
Use two related contracts: generic **captured FU payload to next WB data** for
all five lanes, and **EX forwarding to next WB data** only for ALU/LSU. For
CSR/MDU consumers prove the no-EX-forward/stall/WB-forward path instead.

## Existing theorem boundary

`DUTALUForwardWriteback.alu_forward_to_next_wb_data` assumes two actual edge
views and successful actual evaluations, younger issue capture8324, live
EX8009, FU7967=0, and EX flush7951 disabled. It derives WB capture8256 using
`ICP.issue_capture_with_live_ex_advances_wb`, proves the ALU forward mux,
carries lane0, captures FU selection and selects the next WB lane.
The separate `alu_forward_to_next_valid_wb` adds reset1297 and WB flush8320
disabled. Payload equality alone deliberately does not imply a valid writer.

## FU matrix

| FU | Same-cycle EX commit payload | EX forwarding? | Capture/completion boundary | Additional semantic obligations |
|---|---|---|---|---|
| ALU0, including applicable I/C ALU/branch/link operations |41695 ->8260|Yes when ALU fire; existing theorem|Live/no EX flush gives ALU fire; actual WB capture still needed|Existing data path transport does not prove arithmetic, branch result or rd correctness.|
| LSU1, I/C loads and stores|41694 ->8259|Yes: ALU fire is false for FU1, so forward selects LSU output|EX out.valid selects LSU out.valid41741. Capture can occur only at actual completion/exception path; no fixed one-cycle latency assumption.|Load extension/shift, request-response identity, faults and effective write intent remain separate. Stores normally do not write RF. No A cases are included.|
| MDU2, M operations|41693 ->8258|No; forward data still carries LSU branch|EX out.valid selects MDU out.valid41740. Multiplier/divider completion is multicycle; MDU.scala:181–183 uses isDivReg and unit valid.|Capture-to-WB equality needs no multiplication/division math. Completion result correctness needs stable operation/operands, iteration and exceptional arithmetic cases.|
| CSR3, CSR ops and xRET|41692 ->8257|No|CSR out.valid=valid; EX defaults completion true for FU3. CSR out.bits is rdata, not updated CSR state.|wenFix can suppress effective rfWen; CSR read/write legality, old CSR data, event/return priority and CSR-state correspondence remain separate.|
| MOU4, currently FENCE|constant64 zero ->8255|No|EX defaults completion true; lane4 carries zero|FENCE decoder is InstrS with no RF write. FENCE.I/SFENCE are not admitted by the current instruction assumption; do not enlarge scope.|

The LSU source contains A-related machinery because the hardware supports it,
but this transport layer can treat its final output as an arbitrary word.
That does not establish atomics or require adding A to the proof domain.

## Proposed exact interfaces

Use `store view := ActualRegisterLane.lane_store view` and actual adjacent
`edge_view`s sharing the intermediate full circuit state.

1. `captured_fu_to_next_wb_data`:
   - `fu < 5`, `acc7967 old = from_nat 3 fu`;
   - `is_zero(acc8256 old)=false` (actual WB payload capture);
   - conclusion `acc8025 next = fit(UInt64, acc(commit_port fu) old)`.
   - `commit_port = [8260,8259,8258,8257,8255]`.
   This isolates generic capture and selection. Use actual node types and
   register carries; do not assume a semantic FU result. Existing capture FU
   and destination/write-enable transport can be reused unchanged.
2. `lsu_forward_value_in_view`:
   - actual view, FU7967=1;
   - conclusion `acc8017 = fit(UInt64,acc41694)`.
   ALU valid is false from FU mismatch, so this data equation should not need
   LSU completion or no-fault premises. Add actual widths from wire certificates.
3. `forwardable_fu_to_next_wb_data`:
   - actual adjacent views, `(FU=0 /\ liveEX /\ noEXflush) \/ FU=1`, and
     capture8256;
   - conclusion `acc8025 next = acc8017 old`.
   A wrapper may derive capture8256 from younger capture8324 plus liveEX8009
   using ICP. Do not retain an unnecessary “ALU opcode” premise for LSU.
4. `nonforwardable_fu_ex_selectors_false`:
   - actual view, FU7967 in{2,3,4};
   - conclusions selectors46007=false and46006=false.
   Together with existing scoreboard coverage and writer-exclusion contracts,
   this is the correct route for CSR/MDU consumers. A dependency on a live
   nonforwardable EX writer also blocks selection of an older same-rd WB
   producer (`src1/2Forward` use `!src1/2DependEX` under dontForward1).
5. Keep separate valid/effective-write wrappers:
   - reset1297=false and WBflush8320=false plus capture imply valid7921=true;
   - captured **effective** EX rfWen41698, not raw7963, determines WB write.
   - a killed consumer token must not contribute an architectural update even
     if an LSU fault path's raw forward data was numerically transported.

These are proposed uncompiled interfaces. An exact full-run ISA refinement
still needs the joint pending-effect/operand/history invariant.

## Minimal actual payload certificates

All rows are from current `verification/NutCore.v`; columns are node IDs,
except statement positions explicitly named.

| Lane | FU output -> EX commit port (connection stmt) | WB payload register (decl stmt) | Capture mux (stmt) | Register driver stmt | Next-WB lane alias (stmt) |
|---|---|---|---|---|---|
|0|41695 ->8260 (21817)|7452 (56170)|7451 (56232)|56837|7863 (56613)|
|1|41694 ->8259 (21818)|7450 (56171)|7449 (56233)|56838|7862 (56614)|
|2|41693 ->8258 (21819)|7448 (56172)|7447 (56234)|56839|7861 (56615)|
|3|41692 ->8257 (21820)|7446 (56173)|7445 (56235)|56840|7860 (56616)|
|4|zero64 ->8255 (21821)|7444 (56174)|7443 (56236)|56841|7859 (56617)|

Every capture mux is `mux(8256, EX_commit_port, old_register)`. Each payload
register is UInt64 with inactive-self reset and common clock1298. A generic
five-lane certificate can reuse `ActualRegisterLane.lane_enabled_capture` and
`lane_current_carry`; bind declaration splits, driver splits, no-later-driver,
no-other-declaration and pending register-frame certificates. Only lane0 is
currently supplied by `ALUWritebackPipelineContracts`.

WBU select nodes/statements:

- stmt55734/node8626: validif(FU7879==0,lane7863).
- stmt55735/node8625: mux(FU==1,lane7862,node8626).
- stmt55736/node8624: mux(FU==2,lane7861,node8625).
- stmt55737/node8623: mux(FU==3,lane7860,node8624).
- stmt55738/node8612: mux(FU==4,lane7859,node8623).
- stmt55756/node8610 aliases8612; stmt55866 connects8024; stmt56465 connects8025.

The base validif remains symbolic for FU!=0; proofs for selected lanes1–4
must select the corresponding mux without assuming its arbitrary fallback is
zero. FU0 uses its true validif condition. Restrict to the actual valid FU
codes; unsupported selector codes5–7 are not covered by this interface.

`WBUControlFields.control_fields_two_views` already captures FU7967 into
next observation7879 and rd7962. Its write-enable lane captures effective41698.
This avoids reproving control and payload together.

## Minimal forward, gating and completion certificates

- Reuse `DUTALUForwardValue`'s selected14 statements and type/pending frame
  certificates for the common forward mux. stmt21712/node41747 is ALU fire;
  stmt21713/node41684 chooses41695/41694; stmt21832 connects8016 and56469
  connects8017. Extend its branch proof to FU1.
- EX forwarding FU alias: stmt21833 connects8014 from7967; stmt56470
  connects8015 from8014. ISU dontForward: stmts16224/16225 produce46223/46222
  for FU!=0/FU!=1;16226 produces46202 AND. stmts16243–16246 give negation
  nodes46209/46208 and source forwarding selectors46007/46006. These7
  nodes plus2aliases are enough for no-forward-by-FU once types are certified.
- Completion mux: stmts21704–21708, nodes41753/41751/41752/41750/41702;
  they select LSUvalid41741 for FU1, MDUvalid41740 for FU2, otherwise true,
  then AND liveEX8009. stmt21759 connects EXoutvalid8318. stmt56112 defines
  capture8256=8318 & ready7952; stmt55863 fixes ready7952=true.
  Thus capture -> LSU/MDU completion can be proved without expanding unit
  internals. Internal completion correctness/liveness is a later obligation.
- LSUvalid41741 is stmt18075 alias44983; MDUvalid41740 is stmt18692 alias44407.
  Do not require their internal cones just for generic capture-to-WB equality.
- Effective write intent is independent: stmts21664–21675 combine LSU fault/
  alignment suppression and CSR wenFix41787 (alias42038 atstmt21402) into41698.
  `EffectiveWriteIntent.ex_effective_implies_raw` only proves one direction;
  it cannot justify replacing raw forwarding rfWen with effective rfWen.

## Suggested next implementation order

1. Parameterize the existing lane0 capture/carry proof over the five certified
   payload registers and prove WBU lane selection by actual FU code.
2. Add the LSU branch of forward mux and combine it with capture/carry.
3. Prove no EX forwarding for2/3/4 and connect to scoreboard/token history.
4. Add completion-flag and effective-write qualification contracts before
   claiming actual operand correspondence across LSU exceptions or MDU stalls.
5. Only then connect each FU result to shared reference ISA semantics; none of
   these transport equalities proves the selected value is architecturally right.

## Snapshot hashes

- `verification/NutCore.v`: `cc9157b9490cf1fed4e33ae855c5951a3c9cf7710352ee48746134d7dcf3d64e`
- `verification/proof/DUTALUForwardWriteback.v`: `4292edf2e90e9cbb099fe4ab7167a2ebd02033ec94bcfe35598f793913d0168d`
- `verification/proof/DUTALUForwardValue.v`: `ec7212d3e46940e456ef8a5bb0b82405bfba78790827bbe907769745409815ce`
- `src/main/scala/nutcore/backend/seq/EXU.scala`: `8d5e4d85c1bf07d7b2ae242b2a00c3449acb9d00ef8008319b035357014237f0`
- `src/main/scala/nutcore/backend/seq/ISU.scala`: `c2348c6f71a2fecede15b7c2621023b47b0d8a091e99b9f1f8e37dbfbe18a3e8`
- `src/main/scala/nutcore/backend/seq/WBU.scala`: `2daae7855c50333f0ba2d3b1377ea64043ec0feca627c38e27d6ad481bb02091`
- `src/main/scala/nutcore/backend/fu/MDU.scala`: `a7e042d99b8e65696ca94047a7167efb5ea4600f527dd7b6cfc5d6fb6c38c71e`
- `src/main/scala/nutcore/backend/fu/UnpipelinedLSU.scala`: `d132a9e81a68c0dc6e5aba3a49d4904cec2d441d77470455753e5d576bd431ba`
- `src/main/scala/nutcore/backend/fu/CSR.scala`: `bc89374a196570f374bf71cb7842e087b54a8a079d0b930b7c5f3e3cc9e4613d`
