# Actual ALU to WBU register transfer

The selected physical pipeline register is 7452
(`backend_wbu_io_in_bits_r_commits_0`), UInt64 on backend clock 1298.
Its original declaration is statement 56170 and its original connection is
56837. Actual node 56232 selects EXU commit data 8260 when enable 8256 is
nonzero, otherwise old register 7452. Connection 21817 connects that EXU data
to actual ALU output 41695. Enable node 56112 is EXU out-valid 8318 AND WBU
in-ready 7952.

```mermaid
flowchart LR
  A["ALU 41695, cycle k"] --> B["EXU data 8260"]
  B --> C["next 7452 when enable 8256"]
  C --> D["current 7452, cycle k+1"]
```

`ALUWritebackPipelineContracts.v` uses the existing generic register-driver,
reset/fit, initialization and settlement-frame proofs. Its interfaces state:

- Actual evaluator success plus nonzero enable gives `next[7452] = fit64(ALU)`.
- A following actual evaluator step copies previous `next[7452]` to current
  `7452`.
- Two real evaluator steps compose these facts across the hardware cycle.

All node and connection equations and UInt64 types come from the same actual
settlement. Repeated fits reduce using the library's `low_low` theorem. No
register equality with the ISA reference, input instruction selection, or
invented pipeline delay is assumed. This contract stops at WBU register 7452;
current WBU selection and RF writeback are separate integration obligations.
