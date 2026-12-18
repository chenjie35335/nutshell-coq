From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CSRPortTrapEdges CSRPortTrapSources.
From NutFixed Require Import CSRPortTrap CSRPortInvalidForms CSRPortOpcode.
Module CSRPortDeniedTrap.
Import CSRPortTrap.CSRPortTrapIntent.
Import CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortTrapMasks CSRPortTrapLogic.CSRPortTrapLogic GroupWrites.
Import CSRPortTrap.CSRPortTrapIntent.
Module Invalid:=CSRPortInvalidForms.CSRPortInvalidForms.
Module Op:=CSRPortOpcode.CSRPortOpcode.
Definition sepc_rest (s:Store.t) (base:option command) : option command :=
 let e45363 := branch (active s (19455%num)) (Some (Trap (Store.acc (19147%num) s))) base in
 let e45362 := branch (active s (19449%num)) (Some (Trap (Store.acc (19147%num) s))) e45363 in
 let e45361 := branch (active s (19320%num)) e45362 base in
 let e45359 := branch (active s (19315%num)) e45361 base in
 let e45358 := branch (active s (11610%num)) e45359 None in
 e45358.
Theorem sepc s : Invalid.disabled s -> sepc_reference s = sepc_rest s None.
Proof.
 move=> D.
 pose e45395 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op0 s))) None.
 pose e45394 := branch (active s (30706%num)) e45395 None.
 pose e45393 := branch (active s (30666%num)) e45394 None.
 pose e45387 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e45393 None.
 pose e45391 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op1 s))) e45387.
 pose e45390 := branch (active s (28545%num)) e45391 e45387.
 pose e45389 := branch (active s (28538%num)) e45390 e45387.
 pose e45388 := branch (active s (28500%num)) e45389 e45387.
 pose e45381 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e45388 e45387.
 pose e45385 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op2 s))) e45381.
 pose e45384 := branch (active s (26375%num)) e45385 e45381.
 pose e45383 := branch (active s (26368%num)) e45384 e45381.
 pose e45382 := branch (active s (26329%num)) e45383 e45381.
 pose e45376 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e45382 e45381.
 pose e45379 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op3 s))) e45376.
 pose e45378 := branch (active s (24168%num)) e45379 e45376.
 pose e45377 := branch (active s (24129%num)) e45378 e45376.
 pose e45370 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e45377 e45376.
 pose e45374 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op4 s))) e45370.
 pose e45373 := branch (active s (22008%num)) e45374 e45370.
 pose e45372 := branch (active s (22003%num)) e45373 e45370.
 pose e45371 := branch (active s (21965%num)) e45372 e45370.
 pose e45364 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e45371 e45370.
 pose e45368 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op5 s))) e45364.
 pose e45367 := branch (active s (19676%num)) e45368 e45364.
 pose e45366 := branch (active s (19670%num)) e45367 e45364.
 pose e45365 := branch (active s (19631%num)) e45366 e45364.
 pose e45360 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e45365 e45364.
 have He45387: e45387 = None := Invalid.skip s D Op.RW e45394 None.
 have He45381: e45381 = e45387 := Invalid.skip s D Op.RS e45389 e45387.
 have He45376: e45376 = e45381 := Invalid.skip s D Op.RC e45383 e45381.
 have He45370: e45370 = e45376 := Invalid.skip s D Op.RWI e45378 e45376.
 have He45364: e45364 = e45370 := Invalid.skip s D Op.RSI e45372 e45370.
 have He45360: e45360 = e45364 := Invalid.skip s D Op.RCI e45366 e45364.
 change (sepc_rest s e45360 = sepc_rest s None).
 rewrite He45360 He45364 He45370 He45376 He45381 He45387.
 reflexivity.
Qed.
Print Assumptions sepc.
Definition scause_rest (s:Store.t) (base:option command) : option command :=
 let e31115 := branch (active s (19455%num)) (Some (Trap (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))))) base in
 let e31114 := branch (active s (19449%num)) (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s)))))) e31115 in
 let e31113 := branch (active s (19320%num)) e31114 base in
 let e31111 := branch (active s (19315%num)) e31113 base in
 let e31110 := branch (active s (11610%num)) e31111 None in
 e31110.
Theorem scause s : Invalid.disabled s -> scause_reference s = scause_rest s None.
Proof.
 move=> D.
 pose e31149 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op0 s))) None.
 pose e31148 := branch (active s (30706%num)) e31149 None.
 pose e31147 := branch (active s (30666%num)) e31148 None.
 pose e31141 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31147 None.
 pose e31145 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op1 s))) e31141.
 pose e31144 := branch (active s (28545%num)) e31145 e31141.
 pose e31143 := branch (active s (28538%num)) e31144 e31141.
 pose e31142 := branch (active s (28500%num)) e31143 e31141.
 pose e31135 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31142 e31141.
 pose e31139 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op2 s))) e31135.
 pose e31138 := branch (active s (26375%num)) e31139 e31135.
 pose e31137 := branch (active s (26368%num)) e31138 e31135.
 pose e31136 := branch (active s (26329%num)) e31137 e31135.
 pose e31130 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31136 e31135.
 pose e31133 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op3 s))) e31130.
 pose e31132 := branch (active s (24168%num)) e31133 e31130.
 pose e31131 := branch (active s (24129%num)) e31132 e31130.
 pose e31124 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31131 e31130.
 pose e31128 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op4 s))) e31124.
 pose e31127 := branch (active s (22008%num)) e31128 e31124.
 pose e31126 := branch (active s (22003%num)) e31127 e31124.
 pose e31125 := branch (active s (21965%num)) e31126 e31124.
 pose e31118 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31125 e31124.
 pose e31122 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op5 s))) e31118.
 pose e31121 := branch (active s (19676%num)) e31122 e31118.
 pose e31120 := branch (active s (19670%num)) e31121 e31118.
 pose e31119 := branch (active s (19631%num)) e31120 e31118.
 pose e31112 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31119 e31118.
 have He31141: e31141 = None := Invalid.skip s D Op.RW e31148 None.
 have He31135: e31135 = e31141 := Invalid.skip s D Op.RS e31143 e31141.
 have He31130: e31130 = e31135 := Invalid.skip s D Op.RC e31137 e31135.
 have He31124: e31124 = e31130 := Invalid.skip s D Op.RWI e31132 e31130.
 have He31118: e31118 = e31124 := Invalid.skip s D Op.RSI e31126 e31124.
 have He31112: e31112 = e31118 := Invalid.skip s D Op.RCI e31120 e31118.
 change (scause_rest s e31112 = scause_rest s None).
 rewrite He31112 He31118 He31124 He31130 He31135 He31141.
 reflexivity.
Qed.
Print Assumptions scause.
Definition mcause_rest (s:Store.t) (base:option command) : option command :=
 let e41342 := branch (active s (19334%num)) (Some (Trap (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))))) base in
 let e41341 := branch (active s (19328%num)) (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s)))))) e41342 in
 let e41340 := branch (active s (19320%num)) base e41341 in
 let e41338 := branch (active s (19315%num)) e41340 base in
 let e41337 := branch (active s (11610%num)) e41338 None in
 e41337.
Theorem mcause s : Invalid.disabled s -> mcause_reference s = mcause_rest s None.
Proof.
 move=> D.
 pose e41378 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op0 s))) None.
 pose e41377 := branch (active s (30706%num)) e41378 None.
 pose e41376 := branch (active s (30666%num)) e41377 None.
 pose e41370 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41376 None.
 pose e41374 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op1 s))) e41370.
 pose e41373 := branch (active s (28545%num)) e41374 e41370.
 pose e41372 := branch (active s (28538%num)) e41373 e41370.
 pose e41371 := branch (active s (28500%num)) e41372 e41370.
 pose e41364 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41371 e41370.
 pose e41368 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op2 s))) e41364.
 pose e41367 := branch (active s (26375%num)) e41368 e41364.
 pose e41366 := branch (active s (26368%num)) e41367 e41364.
 pose e41365 := branch (active s (26329%num)) e41366 e41364.
 pose e41359 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41365 e41364.
 pose e41362 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op3 s))) e41359.
 pose e41361 := branch (active s (24168%num)) e41362 e41359.
 pose e41360 := branch (active s (24129%num)) e41361 e41359.
 pose e41353 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41360 e41359.
 pose e41357 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op4 s))) e41353.
 pose e41356 := branch (active s (22008%num)) e41357 e41353.
 pose e41355 := branch (active s (22003%num)) e41356 e41353.
 pose e41354 := branch (active s (21965%num)) e41355 e41353.
 pose e41347 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41354 e41353.
 pose e41351 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op5 s))) e41347.
 pose e41350 := branch (active s (19676%num)) e41351 e41347.
 pose e41349 := branch (active s (19670%num)) e41350 e41347.
 pose e41348 := branch (active s (19631%num)) e41349 e41347.
 pose e41339 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41348 e41347.
 have He41370: e41370 = None := Invalid.skip s D Op.RW e41377 None.
 have He41364: e41364 = e41370 := Invalid.skip s D Op.RS e41372 e41370.
 have He41359: e41359 = e41364 := Invalid.skip s D Op.RC e41366 e41364.
 have He41353: e41353 = e41359 := Invalid.skip s D Op.RWI e41361 e41359.
 have He41347: e41347 = e41353 := Invalid.skip s D Op.RSI e41355 e41353.
 have He41339: e41339 = e41347 := Invalid.skip s D Op.RCI e41349 e41347.
 change (mcause_rest s e41339 = mcause_rest s None).
 rewrite He41339 He41347 He41353 He41359 He41364 He41370.
 reflexivity.
Qed.
Print Assumptions mcause.
Definition mcounteren_rest (s:Store.t) (base:option command) : option command :=
 let e31557 := branch (active s (11610%num)) base None in
 e31557.
Theorem mcounteren s : Invalid.disabled s -> mcounteren_reference s = None.
Proof.
 move=> D.
 pose e31590 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op0 s))) None.
 pose e31589 := branch (active s (30706%num)) e31590 None.
 pose e31588 := branch (active s (30666%num)) e31589 None.
 pose e31582 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31588 None.
 pose e31586 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op1 s))) e31582.
 pose e31585 := branch (active s (28545%num)) e31586 e31582.
 pose e31584 := branch (active s (28538%num)) e31585 e31582.
 pose e31583 := branch (active s (28500%num)) e31584 e31582.
 pose e31576 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31583 e31582.
 pose e31580 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op2 s))) e31576.
 pose e31579 := branch (active s (26375%num)) e31580 e31576.
 pose e31578 := branch (active s (26368%num)) e31579 e31576.
 pose e31577 := branch (active s (26329%num)) e31578 e31576.
 pose e31571 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31577 e31576.
 pose e31574 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op3 s))) e31571.
 pose e31573 := branch (active s (24168%num)) e31574 e31571.
 pose e31572 := branch (active s (24129%num)) e31573 e31571.
 pose e31565 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31572 e31571.
 pose e31569 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op4 s))) e31565.
 pose e31568 := branch (active s (22008%num)) e31569 e31565.
 pose e31567 := branch (active s (22003%num)) e31568 e31565.
 pose e31566 := branch (active s (21965%num)) e31567 e31565.
 pose e31559 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31566 e31565.
 pose e31563 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op5 s))) e31559.
 pose e31562 := branch (active s (19676%num)) e31563 e31559.
 pose e31561 := branch (active s (19670%num)) e31562 e31559.
 pose e31560 := branch (active s (19631%num)) e31561 e31559.
 pose e31558 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31560 e31559.
 have He31582: e31582 = None := Invalid.skip s D Op.RW e31589 None.
 have He31576: e31576 = e31582 := Invalid.skip s D Op.RS e31584 e31582.
 have He31571: e31571 = e31576 := Invalid.skip s D Op.RC e31578 e31576.
 have He31565: e31565 = e31571 := Invalid.skip s D Op.RWI e31573 e31571.
 have He31559: e31559 = e31565 := Invalid.skip s D Op.RSI e31567 e31565.
 have He31558: e31558 = e31559 := Invalid.skip s D Op.RCI e31561 e31559.
 change (mcounteren_rest s e31558 = None).
 rewrite He31558 He31559 He31565 He31571 He31576 He31582.
 unfold mcounteren_rest, branch. by case:(active s (11610%num)).
Qed.
Print Assumptions mcounteren.
End CSRPortDeniedTrap.
