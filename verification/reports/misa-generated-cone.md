# Assertion 44: generated misa cone audit

This is a source/AST audit, not a Coq proof, execution witness, or counterexample.
Indices below are the suffixes of `lo_module_0_stmt_N` in `verification/NutCore.v`.
Names are copied from `verification/reports/identifiers.tsv`.

## Checker observations and state

Predicate 8704 (statement 55518) compares DUT 8535 with reference 9017.
DUT chain: 8535 <- 8534 <- 7760 <- 7759 <- 8253 <- 41660 <- 42031 <- 41912.
41912 is a 64-bit delayed-observation register (statement 20883); its next driver
is 41911 (statement 21510). 41911 is the 64-bit DUT misa register (18955).
Both register declarations have a false reset expression and self reset value;
the synchronous reset behavior is instead in the next-state mux for 41911.

DUT 41911 next = mux 41544 41986 41985 (21456).
41986 is the initialization expression (18954); it ORs 44310 (2 shifted left
62) with extension expression 44309. 41985 = mux 43903 43902 41911 (19479).
Write enable 43903 = 43804 AND 43908 (19474). Write value 43902 = 43905 OR
43904 (19478); 43905 = 43706 AND 43907; 43906 = NOT 43907.
43907 (19074) is mux true all-ones64 zero64: the actual write mask is all ones.
43706 <- 44054, the CSR write-data expression. Exact remaining gate/data drivers
are included below rather than assumed to match the reference.

Reference comparison observes a combinational next result, not its state
register directly: 9017 <- 9848 <- 10205 <- 14580. 14580 = mux 9772 14663
14662 (51689); 9772 <- 8900 <- 8603 is the reference valid path.
14662 <- 9698 <- 9697 is the hold path. 9697 is the 64-bit reference misa
register (54177), with false reset/self reset declaration. Its next driver
(54562) is mux 8902 9849 9848. Reset 8902 <- 8604 <- 7922; initialization
9849 <- 10148 <- 10149, where 10149 ORs 10152 (2 shifted left 62) with10151.

## Reference write branch inspected

14663 (51102) selects 15324 when decoder gate15276 holds, otherwise15323.
15276 compares a 15-bit instruction classification value with40510.
15324 ->15419 ->15477 ->15503 form conditional gates, with fallback15323.
15503 selects15927 when15928 holds;15928 compares15513 to12-bit0x301
(statement50507).15927 ORs15930 and15929 (50514): this is one concrete misa
write-data branch. **15323 is an unresolved alternative decoder tree**, not a
proved hold value; other CSR instruction forms can reach additional branches.

## Precise remaining obligations

1. Evaluate and compare both complete initialization extension trees; identical
MXL subexpressions alone do not prove identical reset values.
2. Prove actual DUT enable/address/data equations for43804,43908,44054 and the
reference instruction cases, including every alternative under15323.
3. Relate CSR instruction, source operand and write operation at the two actual
execution phases. Matching default masks does not establish these relations.
4. Prove a joint history invariant connecting DUT41911, delayed41912, reference
9697 and next output9848, including reset, hold, write and checker enable.
5. Transport through the successful full run relation and discharge the exact
original44 endpoint; no extra no-write premise is permitted.

No existing `Admitted` or generated declaration was changed by this audit.

## Exact selected declarations

Generated source SHA256: `cc9157b9490cf1fed4e33ae855c5951a3c9cf7710352ee48746134d7dcf3d64e`.

### ID 8253: NutCore:backend_exu_resultCSRWire_misa

Source line 16960.

```coq
Definition lo_module_0_stmt_16883 : fstmt VarOrder.T := (@Swire VarOrder.T (8253%num) (Fuint 64)).
```

### ID 41544: NutCore:backend_exu_csr_reset

Source line 18789.

```coq
Definition lo_module_0_stmt_18712 : fstmt VarOrder.T := (@Swire VarOrder.T (41544%num) (Fuint 1)).
```

### ID 41660: NutCore:backend_exu_csr_resultCSRWire_0_misa

Source line 18895.

```coq
Definition lo_module_0_stmt_18818 : fstmt VarOrder.T := (@Swire VarOrder.T (41660%num) (Fuint 64)).
```

### ID 41986: NutCore:backend_exu_csr_misaInitVal

Source line 19031.

```coq
Definition lo_module_0_stmt_18954 : fstmt VarOrder.T := (@Snode VarOrder.T (41986%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (44310%num)) (@Eref VarOrder.T (44309%num)))).
```

### ID 41911: NutCore:backend_exu_csr_misa

Source line 19032.

```coq
Definition lo_module_0_stmt_18955 : fstmt VarOrder.T := (@Sreg VarOrder.T (@mk_freg VarOrder.T (41911%num) (Fuint 64) (41545%num) (@Rst VarOrder.T (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (41911%num))))).
```

### ID 43907: NutCore:backend_exu_csr__T_35

Source line 19151.

```coq
Definition lo_module_0_stmt_19074 : fstmt VarOrder.T := (@Snode VarOrder.T (43907%num) (@Emux VarOrder.T (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 64) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]))).
```

### ID 44055: NutCore:backend_exu_csr__wdata_T_17

Source line 19366.

```coq
Definition lo_module_0_stmt_19289 : fstmt VarOrder.T := (@Snode VarOrder.T (44055%num) (@Emux VarOrder.T (@Eref VarOrder.T (44066%num)) (@Eref VarOrder.T (44065%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))).
```

### ID 44056: NutCore:backend_exu_csr__wdata_T_21

Source line 19370.

```coq
Definition lo_module_0_stmt_19293 : fstmt VarOrder.T := (@Snode VarOrder.T (44056%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (44058%num)) (@Eref VarOrder.T (44057%num)))).
```

### ID 44054: NutCore:backend_exu_csr__wdata_T_22

Source line 19371.

```coq
Definition lo_module_0_stmt_19294 : fstmt VarOrder.T := (@Snode VarOrder.T (44054%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (44056%num)) (@Eref VarOrder.T (44055%num)))).
```

### ID 43706: NutCore:backend_exu_csr_wdata

Source line 19372.

```coq
Definition lo_module_0_stmt_19295 : fstmt VarOrder.T := (@Snode VarOrder.T (43706%num) (@Eref VarOrder.T (44054%num))).
```

### ID 43804: NutCore:backend_exu_csr__T_72

Source line 19407.

```coq
Definition lo_module_0_stmt_19330 : fstmt VarOrder.T := (@Snode VarOrder.T (43804%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43314%num)) (@Eref VarOrder.T (44026%num)))).
```

### ID 43908: NutCore:backend_exu_csr__T_105

Source line 19550.

```coq
Definition lo_module_0_stmt_19473 : fstmt VarOrder.T := (@Snode VarOrder.T (43908%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (43683%num)) (@Econst VarOrder.T (Fuint 10) [:: true; false; false; false; false; false; false; false; true; true]))).
```

### ID 43903: NutCore:backend_exu_csr__T_106

Source line 19551.

```coq
Definition lo_module_0_stmt_19474 : fstmt VarOrder.T := (@Snode VarOrder.T (43903%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43804%num)) (@Eref VarOrder.T (43908%num)))).
```

### ID 43905: NutCore:backend_exu_csr__misa_T

Source line 19552.

```coq
Definition lo_module_0_stmt_19475 : fstmt VarOrder.T := (@Snode VarOrder.T (43905%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43706%num)) (@Eref VarOrder.T (43907%num)))).
```

### ID 43906: NutCore:backend_exu_csr__misa_T_1

Source line 19553.

```coq
Definition lo_module_0_stmt_19476 : fstmt VarOrder.T := (@Snode VarOrder.T (43906%num) (@Eprim_unop VarOrder.T Unot (@Eref VarOrder.T (43907%num)))).
```

### ID 43904: NutCore:backend_exu_csr__misa_T_2

Source line 19554.

```coq
Definition lo_module_0_stmt_19477 : fstmt VarOrder.T := (@Snode VarOrder.T (43904%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41911%num)) (@Eref VarOrder.T (43906%num)))).
```

### ID 43902: NutCore:backend_exu_csr__misa_T_3

Source line 19555.

```coq
Definition lo_module_0_stmt_19478 : fstmt VarOrder.T := (@Snode VarOrder.T (43902%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (43905%num)) (@Eref VarOrder.T (43904%num)))).
```

### ID 41985: NutCore:backend_exu_csr__GEN_18

Source line 19556.

```coq
Definition lo_module_0_stmt_19479 : fstmt VarOrder.T := (@Snode VarOrder.T (41985%num) (@Emux VarOrder.T (@Eref VarOrder.T (43903%num)) (@Eref VarOrder.T (43902%num)) (@Eref VarOrder.T (41911%num)))).
```

### ID 41912: NutCore:backend_exu_csr_resultCSRWire_misa_REG

Source line 20960.

```coq
Definition lo_module_0_stmt_20883 : fstmt VarOrder.T := (@Sreg VarOrder.T (@mk_freg VarOrder.T (41912%num) (Fuint 64) (41545%num) (@Rst VarOrder.T (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (41912%num))))).
```

### ID 42031: NutCore:backend_exu_csr_resultCSRWire_misa

Source line 21425.

```coq
Definition lo_module_0_stmt_21348 : fstmt VarOrder.T := (@Snode VarOrder.T (42031%num) (@Eref VarOrder.T (41912%num))).
```

### ID 41660: NutCore:backend_exu_csr_resultCSRWire_0_misa

Source line 21488.

```coq
Definition lo_module_0_stmt_21411 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (41660%num) (@Eref VarOrder.T (42031%num))).
```

### ID 41911: NutCore:backend_exu_csr_misa

Source line 21533.

```coq
Definition lo_module_0_stmt_21456 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (41911%num) (@Emux VarOrder.T (@Eref VarOrder.T (41544%num)) (@Eref VarOrder.T (41986%num)) (@Eref VarOrder.T (41985%num)))).
```

### ID 41912: NutCore:backend_exu_csr_resultCSRWire_misa_REG

Source line 21587.

```coq
Definition lo_module_0_stmt_21510 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (41912%num) (@Eref VarOrder.T (41911%num))).
```

### ID 8253: NutCore:backend_exu_resultCSRWire_misa

Source line 21934.

```coq
Definition lo_module_0_stmt_21857 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (8253%num) (@Eref VarOrder.T (41660%num))).
```

### ID 41544: NutCore:backend_exu_csr_reset

Source line 22045.

```coq
Definition lo_module_0_stmt_21968 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (41544%num) (@Eref VarOrder.T (8010%num))).
```

### ID 7922: NutCore:backend_wbu_reset

Source line 22184.

```coq
Definition lo_module_0_stmt_22107 : fstmt VarOrder.T := (@Swire VarOrder.T (7922%num) (Fuint 1)).
```

### ID 7760: NutCore:backend_wbu_ConnectCheckerResult_UniqueIdCSR_misa

Source line 22317.

```coq
Definition lo_module_0_stmt_22240 : fstmt VarOrder.T := (@Swire VarOrder.T (7760%num) (Fuint 64)).
```

### ID 8604: NutCore:backend_wbu_checker_reset

Source line 22363.

```coq
Definition lo_module_0_stmt_22286 : fstmt VarOrder.T := (@Swire VarOrder.T (8604%num) (Fuint 1)).
```

### ID 8603: NutCore:backend_wbu_checker_io_instCommit_valid

Source line 22364.

```coq
Definition lo_module_0_stmt_22287 : fstmt VarOrder.T := (@Swire VarOrder.T (8603%num) (Fuint 1)).
```

### ID 8535: NutCore:backend_wbu_checker_io_result_csr_misa

Source line 22400.

```coq
Definition lo_module_0_stmt_22323 : fstmt VarOrder.T := (@Swire VarOrder.T (8535%num) (Fuint 64)).
```

### ID 8902: NutCore:backend_wbu_checker_specCore_reset

Source line 22475.

```coq
Definition lo_module_0_stmt_22398 : fstmt VarOrder.T := (@Swire VarOrder.T (8902%num) (Fuint 1)).
```

### ID 8900: NutCore:backend_wbu_checker_specCore_io_valid

Source line 22477.

```coq
Definition lo_module_0_stmt_22400 : fstmt VarOrder.T := (@Swire VarOrder.T (8900%num) (Fuint 1)).
```

### ID 9017: NutCore:backend_wbu_checker_specCore_io_next_csr_misa

Source line 22626.

```coq
Definition lo_module_0_stmt_22549 : fstmt VarOrder.T := (@Swire VarOrder.T (9017%num) (Fuint 64)).
```

### ID 9772: NutCore:backend_wbu_checker_specCore_trans_io_valid

Source line 22671.

```coq
Definition lo_module_0_stmt_22594 : fstmt VarOrder.T := (@Swire VarOrder.T (9772%num) (Fuint 1)).
```

### ID 9698: NutCore:backend_wbu_checker_specCore_trans_io_now_csr_misa

Source line 22750.

```coq
Definition lo_module_0_stmt_22673 : fstmt VarOrder.T := (@Swire VarOrder.T (9698%num) (Fuint 64)).
```

### ID 9848: NutCore:backend_wbu_checker_specCore_trans_io_next_csr_misa

Source line 22820.

```coq
Definition lo_module_0_stmt_22743 : fstmt VarOrder.T := (@Swire VarOrder.T (9848%num) (Fuint 64)).
```

### ID 15276: NutCore:backend_wbu_checker_specCore_trans__T_1961

Source line 23868.

```coq
Definition lo_module_0_stmt_23791 : fstmt VarOrder.T := (@Snode VarOrder.T (15276%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 15) [:: true; true; false; false; true; true; true; false; false; false; false; false; true; true; true]) (@Eref VarOrder.T (40510%num)))).
```

### ID 14662: NutCore:backend_wbu_checker_specCore_trans_now_csr_misa

Source line 28817.

```coq
Definition lo_module_0_stmt_28740 : fstmt VarOrder.T := (@Snode VarOrder.T (14662%num) (@Eref VarOrder.T (9698%num))).
```

### ID 15513: NutCore:backend_wbu_checker_specCore_trans_csrAddr

Source line 29150.

```coq
Definition lo_module_0_stmt_29073 : fstmt VarOrder.T := (@Snode VarOrder.T (15513%num) (@Eref VarOrder.T (35934%num))).
```

### ID 15395: NutCore:backend_wbu_checker_specCore_trans__T_1968

Source line 29155.

```coq
Definition lo_module_0_stmt_29078 : fstmt VarOrder.T := (@Snode VarOrder.T (15395%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (35861%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))).
```

### ID 15453: NutCore:backend_wbu_checker_specCore_trans__T_1969

Source line 29156.

```coq
Definition lo_module_0_stmt_29079 : fstmt VarOrder.T := (@Snode VarOrder.T (15453%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (21679%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))).
```

### ID 15479: NutCore:backend_wbu_checker_specCore_trans_has_15

Source line 29224.

```coq
Definition lo_module_0_stmt_29147 : fstmt VarOrder.T := (@Snode VarOrder.T (15479%num) (@Emux VarOrder.T (@Eref VarOrder.T (35865%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (35864%num)))).
```

### ID 15323: NutCore:backend_wbu_checker_specCore_trans__GEN_11137

Source line 50260.

```coq
Definition lo_module_0_stmt_50183 : fstmt VarOrder.T := (@Snode VarOrder.T (15323%num) (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16255%num)) (@Eref VarOrder.T (16254%num)))).
```

### ID 15928: NutCore:backend_wbu_checker_specCore_trans__T_1980

Source line 50584.

```coq
Definition lo_module_0_stmt_50507 : fstmt VarOrder.T := (@Snode VarOrder.T (15928%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (15513%num)) (@Econst VarOrder.T (Fuint 12) [:: true; false; false; false; false; false; false; false; true; true; false; false]))).
```

### ID 15930: NutCore:backend_wbu_checker_specCore_trans__next_csr_misa_T_32

Source line 50588.

```coq
Definition lo_module_0_stmt_50511 : fstmt VarOrder.T := (@Snode VarOrder.T (15930%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (14662%num)) (@Eref VarOrder.T (15932%num)))).
```

### ID 15929: NutCore:backend_wbu_checker_specCore_trans__next_csr_misa_T_34

Source line 50590.

```coq
Definition lo_module_0_stmt_50513 : fstmt VarOrder.T := (@Snode VarOrder.T (15929%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (15509%num)) (@Eref VarOrder.T (15931%num)))).
```

### ID 15927: NutCore:backend_wbu_checker_specCore_trans__next_csr_misa_T_35

Source line 50591.

```coq
Definition lo_module_0_stmt_50514 : fstmt VarOrder.T := (@Snode VarOrder.T (15927%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (15930%num)) (@Eref VarOrder.T (15929%num)))).
```

### ID 15503: NutCore:backend_wbu_checker_specCore_trans__GEN_11214

Source line 50592.

```coq
Definition lo_module_0_stmt_50515 : fstmt VarOrder.T := (@Snode VarOrder.T (15503%num) (@Emux VarOrder.T (@Eref VarOrder.T (15928%num)) (@Eref VarOrder.T (15927%num)) (@Eref VarOrder.T (15323%num)))).
```

### ID 15477: NutCore:backend_wbu_checker_specCore_trans__GEN_11244

Source line 51038.

```coq
Definition lo_module_0_stmt_50961 : fstmt VarOrder.T := (@Snode VarOrder.T (15477%num) (@Emux VarOrder.T (@Eref VarOrder.T (15479%num)) (@Eref VarOrder.T (15503%num)) (@Eref VarOrder.T (15323%num)))).
```

### ID 15419: NutCore:backend_wbu_checker_specCore_trans__GEN_11273

Source line 51063.

```coq
Definition lo_module_0_stmt_50986 : fstmt VarOrder.T := (@Snode VarOrder.T (15419%num) (@Emux VarOrder.T (@Eref VarOrder.T (15453%num)) (@Eref VarOrder.T (15477%num)) (@Eref VarOrder.T (15323%num)))).
```

### ID 15324: NutCore:backend_wbu_checker_specCore_trans__GEN_11334

Source line 51120.

```coq
Definition lo_module_0_stmt_51043 : fstmt VarOrder.T := (@Snode VarOrder.T (15324%num) (@Emux VarOrder.T (@Eref VarOrder.T (15395%num)) (@Eref VarOrder.T (15419%num)) (@Eref VarOrder.T (15323%num)))).
```

### ID 14663: NutCore:backend_wbu_checker_specCore_trans__GEN_11405

Source line 51179.

```coq
Definition lo_module_0_stmt_51102 : fstmt VarOrder.T := (@Snode VarOrder.T (14663%num) (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15324%num)) (@Eref VarOrder.T (15323%num)))).
```

### ID 14580: NutCore:backend_wbu_checker_specCore_trans__GEN_11675

Source line 51766.

```coq
Definition lo_module_0_stmt_51689 : fstmt VarOrder.T := (@Snode VarOrder.T (14580%num) (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14663%num)) (@Eref VarOrder.T (14662%num)))).
```

### ID 10205: NutCore:backend_wbu_checker_specCore_trans_next_csr_misa

Source line 51827.

```coq
Definition lo_module_0_stmt_51750 : fstmt VarOrder.T := (@Snode VarOrder.T (10205%num) (@Eref VarOrder.T (14580%num))).
```

### ID 9848: NutCore:backend_wbu_checker_specCore_trans_io_next_csr_misa

Source line 54137.

```coq
Definition lo_module_0_stmt_54060 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (9848%num) (@Eref VarOrder.T (10205%num))).
```

### ID 10152: NutCore:backend_wbu_checker_specCore__state_state_csr_misaInitVal_T

Source line 54179.

```coq
Definition lo_module_0_stmt_54102 : fstmt VarOrder.T := (@Snode VarOrder.T (10152%num) (@Eprim_unop VarOrder.T (Ushl 62) (@Econst VarOrder.T (Fuint 2) [:: false; true]))).
```

### ID 10151: NutCore:backend_wbu_checker_specCore__state_state_csr_misaInitVal_T_12

Source line 54191.

```coq
Definition lo_module_0_stmt_54114 : fstmt VarOrder.T := (@Snode VarOrder.T (10151%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (10154%num)) (@Eref VarOrder.T (10153%num)))).
```

### ID 10149: NutCore:backend_wbu_checker_specCore_state_state_csr_misaInitVal

Source line 54192.

```coq
Definition lo_module_0_stmt_54115 : fstmt VarOrder.T := (@Snode VarOrder.T (10149%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (10152%num)) (@Eref VarOrder.T (10151%num)))).
```

### ID 9697: NutCore:backend_wbu_checker_specCore_state_csr_misa

Source line 54254.

```coq
Definition lo_module_0_stmt_54177 : fstmt VarOrder.T := (@Sreg VarOrder.T (@mk_freg VarOrder.T (9697%num) (Fuint 64) (8903%num) (@Rst VarOrder.T (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (9697%num))))).
```

### ID 10148: NutCore:backend_wbu_checker_specCore_state_state_csr_csr_misa

Source line 54324.

```coq
Definition lo_module_0_stmt_54247 : fstmt VarOrder.T := (@Snode VarOrder.T (10148%num) (@Eref VarOrder.T (10149%num))).
```

### ID 9849: NutCore:backend_wbu_checker_specCore_state_state_csr_misa

Source line 54325.

```coq
Definition lo_module_0_stmt_54248 : fstmt VarOrder.T := (@Snode VarOrder.T (9849%num) (@Eref VarOrder.T (10148%num))).
```

### ID 9017: NutCore:backend_wbu_checker_specCore_io_next_csr_misa

Source line 54564.

```coq
Definition lo_module_0_stmt_54487 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (9017%num) (@Eref VarOrder.T (9848%num))).
```

### ID 9697: NutCore:backend_wbu_checker_specCore_state_csr_misa

Source line 54639.

```coq
Definition lo_module_0_stmt_54562 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (9697%num) (@Emux VarOrder.T (@Eref VarOrder.T (8902%num)) (@Eref VarOrder.T (9849%num)) (@Eref VarOrder.T (9848%num)))).
```

### ID 9772: NutCore:backend_wbu_checker_specCore_trans_io_valid

Source line 54679.

```coq
Definition lo_module_0_stmt_54602 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (9772%num) (@Eref VarOrder.T (8900%num))).
```

### ID 9698: NutCore:backend_wbu_checker_specCore_trans_io_now_csr_misa

Source line 54720.

```coq
Definition lo_module_0_stmt_54643 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (9698%num) (@Eref VarOrder.T (9697%num))).
```

### ID 8704: NutCore:backend_wbu_checker__T_215

Source line 55595.

```coq
Definition lo_module_0_stmt_55518 : fstmt VarOrder.T := (@Snode VarOrder.T (8704%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (8535%num)) (@Eref VarOrder.T (9017%num)))).
```

### ID 8902: NutCore:backend_wbu_checker_specCore_reset

Source line 55753.

```coq
Definition lo_module_0_stmt_55676 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (8902%num) (@Eref VarOrder.T (8604%num))).
```

### ID 8900: NutCore:backend_wbu_checker_specCore_io_valid

Source line 55755.

```coq
Definition lo_module_0_stmt_55678 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (8900%num) (@Eref VarOrder.T (8603%num))).
```

### ID 8534: NutCore:backend_wbu_csr_misa

Source line 55899.

```coq
Definition lo_module_0_stmt_55822 : fstmt VarOrder.T := (@Snode VarOrder.T (8534%num) (@Eref VarOrder.T (7760%num))).
```

### ID 8604: NutCore:backend_wbu_checker_reset

Source line 55951.

```coq
Definition lo_module_0_stmt_55874 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (8604%num) (@Eref VarOrder.T (7922%num))).
```

### ID 8603: NutCore:backend_wbu_checker_io_instCommit_valid

Source line 55952.

```coq
Definition lo_module_0_stmt_55875 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (8603%num) (@Eref VarOrder.T (8388%num))).
```

### ID 8535: NutCore:backend_wbu_checker_io_result_csr_misa

Source line 55988.

```coq
Definition lo_module_0_stmt_55911 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (8535%num) (@Eref VarOrder.T (8534%num))).
```

### ID 7759: NutCore:backend_resultCSRWire_misa

Source line 56317.

```coq
Definition lo_module_0_stmt_56240 : fstmt VarOrder.T := (@Snode VarOrder.T (7759%num) (@Eref VarOrder.T (8253%num))).
```

### ID 7922: NutCore:backend_wbu_reset

Source line 56631.

```coq
Definition lo_module_0_stmt_56554 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (7922%num) (@Eref VarOrder.T (1297%num))).
```

### ID 7760: NutCore:backend_wbu_ConnectCheckerResult_UniqueIdCSR_misa

Source line 56756.

```coq
Definition lo_module_0_stmt_56679 : fstmt VarOrder.T := (@Sfcnct VarOrder.T (7760%num) (@Eref VarOrder.T (7759%num))).
```

