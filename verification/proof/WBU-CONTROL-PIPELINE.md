# EXU to WBU control and valid

The actual `PipelineConnect(exu.io.out, wbu.io.in, true.B, io.flush(1))`
(Backend.scala:685) captures all three control fields on enable 8256. Their
original registered lanes are:

| Field | Width | EXU source | Register | Mux node | WBU observation |
| --- | --- | --- | --- | --- | --- |
| fuType | 3 | 7967 via 8276 | 7484 | 7483 | 7879 |
| rfDest | 5 | 7962 via 8271 | 7474 | 7473 | 8027 via 7874/8026 |
| rfWen payload | 1 | masked EXU result 41698 via 8272 | 7476 | 7475 | 7875 |

FuType UInt3 is separate from the ALU's UInt4 operation selector. EXU's output
rfWen is masked for LSU/CSR conditions (EXU.scala:90); the proof does not assume
that raw input rfWen 7963 automatically equals that output.

Data/control capture does **not** imply following-cycle valid. The actual
valid register is 7568. Its driver implements, in priority order:

```
next_valid = reset1297 ? 0 : flush8320 ? 0 : fire8322 ? 1 : 0
```

Fire8322 and enable8256 are separate nodes of the same actual
`EXU.out.valid8318 & WBU.in.ready7952` expression. WBU ready is constant true.
The last zero follows from `rightOutFire=true`, not a guessed hold behavior.
WBU current valid7921 is the registered 7568 value; its current assignment has
no combinational `!flush` guard (`Pipeline.scala` explicitly comments it out).

`WBUControlContract.actual_controls_two_cycles` proves from two real successful
evaluator calls that first-cycle fire, no reset and no flush, plus first-cycle
EXU fuType0, destination1 and masked rfWen1, imply second-cycle WBU fuType0,
RF destination1, RF write-enable1 and WBU valid1. The latter valid fact is
proved through actual initialization, register drivers, final fitting and the
next evaluation's current-state transfer. It is not an assumed after.valid.

`ActualFlatEdgeView` packages a single successful evaluator snapshot including
all original node/connection equations. `ActualRegisterLane` supplies common
single-lane capture/carry lemmas. The control proofs instantiate them with
closed AST/source binding certificates instead of copying the two-register
TLB proof. Qualified library references avoid re-exporting nested aliases of
large modules; this keeps downstream module signature checking tractable.

All six new control modules compile. The actual two-cycle aggregate prints
`Closed under the global context`. Full recursive coverage is tracked by the
integration owner's final ADD/writeback aggregate. These results do not yet
prove raw EXU input rfWen7963 passes the LSU/CSR masks, nor an ISA reference RF
correspondence; those remain explicit integration obligations.
