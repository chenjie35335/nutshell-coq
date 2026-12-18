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
From NutFixed Require Import CheckerRows.
From NutFixed Require Import CSRPortTrap CSRPortGuardPolicy CSRPortIRQRoute CSRPortWritePolicy CSRPortOpcode.
Module CSRPortTrapRoute.
Import CSRPortTrap.CSRPortTrapIntent CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.
Import CSRPortTrap.CSRPortTrapIntent.
Module W:=CSRPortWritePolicy.CSRPortWritePolicy.
Module O:=CSRPortOpcode.CSRPortOpcode.
Module Rte:=CSRPortIRQRoute.CSRPortIRQRoute.
Definition slot s n (r:request) (base:option command) :=
 if W.hit s n then Some (Software r) else base.
Lemma step_RW s f cmd prev : opcode (Store.acc 19145%num s) = O.literal32 f ->
 branch (O.group O.RW (opcode (Store.acc 19145%num s))) (branch (active s 30666%num) (branch (active s 30706%num) cmd prev) prev) prev =
 (if O.same O.RW f then if W.permit O.RW s then cmd else prev else prev).
Proof.
 move=> Code. rewrite Code O.onehot. cbn [W.permit].
 by case:(O.same O.RW f);case:(active s 30666%num);case:(active s 30706%num).
Qed.
Lemma step_RS s f cmd prev : opcode (Store.acc 19145%num s) = O.literal32 f ->
 branch (O.group O.RS (opcode (Store.acc 19145%num s))) (branch (active s 28500%num) (branch (active s 28538%num) (branch (active s 28545%num) cmd prev) prev) prev) prev =
 (if O.same O.RS f then if W.permit O.RS s then cmd else prev else prev).
Proof.
 move=> Code. rewrite Code O.onehot. cbn [W.permit].
 by case:(O.same O.RS f);case:(active s 28500%num);case:(active s 28538%num);case:(active s 28545%num).
Qed.
Lemma step_RC s f cmd prev : opcode (Store.acc 19145%num s) = O.literal32 f ->
 branch (O.group O.RC (opcode (Store.acc 19145%num s))) (branch (active s 26329%num) (branch (active s 26368%num) (branch (active s 26375%num) cmd prev) prev) prev) prev =
 (if O.same O.RC f then if W.permit O.RC s then cmd else prev else prev).
Proof.
 move=> Code. rewrite Code O.onehot. cbn [W.permit].
 by case:(O.same O.RC f);case:(active s 26329%num);case:(active s 26368%num);case:(active s 26375%num).
Qed.
Lemma step_RWI s f cmd prev : opcode (Store.acc 19145%num s) = O.literal32 f ->
 branch (O.group O.RWI (opcode (Store.acc 19145%num s))) (branch (active s 24129%num) (branch (active s 24168%num) cmd prev) prev) prev =
 (if O.same O.RWI f then if W.permit O.RWI s then cmd else prev else prev).
Proof.
 move=> Code. rewrite Code O.onehot. cbn [W.permit].
 by case:(O.same O.RWI f);case:(active s 24129%num);case:(active s 24168%num).
Qed.
Lemma step_RSI s f cmd prev : opcode (Store.acc 19145%num s) = O.literal32 f ->
 branch (O.group O.RSI (opcode (Store.acc 19145%num s))) (branch (active s 21965%num) (branch (active s 22003%num) (branch (active s 22008%num) cmd prev) prev) prev) prev =
 (if O.same O.RSI f then if W.permit O.RSI s then cmd else prev else prev).
Proof.
 move=> Code. rewrite Code O.onehot. cbn [W.permit].
 by case:(O.same O.RSI f);case:(active s 21965%num);case:(active s 22003%num);case:(active s 22008%num).
Qed.
Lemma step_RCI s f cmd prev : opcode (Store.acc 19145%num s) = O.literal32 f ->
 branch (O.group O.RCI (opcode (Store.acc 19145%num s))) (branch (active s 19631%num) (branch (active s 19670%num) (branch (active s 19676%num) cmd prev) prev) prev) prev =
 (if O.same O.RCI f then if W.permit O.RCI s then cmd else prev else prev).
Proof.
 move=> Code. rewrite Code O.onehot. cbn [W.permit].
 by case:(O.same O.RCI f);case:(active s 19631%num);case:(active s 19670%num);case:(active s 19676%num).
Qed.
Lemma sepc_ref s f : active s 11610%num=true -> active s 19315%num=false ->
 opcode (Store.acc 19145%num s)=O.literal32 f ->
 sepc_reference s = if W.permit f s then slot s 321 (O.drive f s) None else None.
Proof.
 move=> Live Clear Code.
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
 pose e45363 := branch (active s (19455%num)) (Some (Trap (Store.acc (19147%num) s))) e45360.
 pose e45362 := branch (active s (19449%num)) (Some (Trap (Store.acc (19147%num) s))) e45363.
 pose e45361 := branch (active s (19320%num)) e45362 e45360.
 pose e45359 := branch (active s (19315%num)) e45361 e45360.
 have He45387:e45387 = (if O.same O.RW f then if W.permit O.RW s then (slot s 321 (O.drive O.RW s) None) else None else None) := step_RW s f (slot s 321 (O.drive O.RW s) None) None Code.
 have He45381:e45381 = (if O.same O.RS f then if W.permit O.RS s then (slot s 321 (O.drive O.RS s) e45387) else e45387 else e45387) := step_RS s f (slot s 321 (O.drive O.RS s) e45387) e45387 Code.
 have He45376:e45376 = (if O.same O.RC f then if W.permit O.RC s then (slot s 321 (O.drive O.RC s) e45381) else e45381 else e45381) := step_RC s f (slot s 321 (O.drive O.RC s) e45381) e45381 Code.
 have He45370:e45370 = (if O.same O.RWI f then if W.permit O.RWI s then (slot s 321 (O.drive O.RWI s) e45376) else e45376 else e45376) := step_RWI s f (slot s 321 (O.drive O.RWI s) e45376) e45376 Code.
 have He45364:e45364 = (if O.same O.RSI f then if W.permit O.RSI s then (slot s 321 (O.drive O.RSI s) e45370) else e45370 else e45370) := step_RSI s f (slot s 321 (O.drive O.RSI s) e45370) e45370 Code.
 have He45360:e45360 = (if O.same O.RCI f then if W.permit O.RCI s then (slot s 321 (O.drive O.RCI s) e45364) else e45364 else e45364) := step_RCI s f (slot s 321 (O.drive O.RCI s) e45364) e45364 Code.
 change (branch (active s 11610%num) (branch (active s (19315%num)) e45361 e45360) None = if W.permit f s then slot s 321 (O.drive f s) None else None).
 rewrite Live ?Clear He45360 He45364 He45370 He45376 He45381 He45387. destruct f;reflexivity.
Qed.
Lemma sepc_dut x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 active x 77895%num=false ->
 sepc_issue x = if Rte.writing x then slot y 321 (ex_request x) None else None.
Proof.
 move=> Width Len Same Clear.
 unfold sepc_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset, choose. rewrite ?Clear.
 change ((if active x 76042%num then None else (if Rte.strobe x 9 321 then Some (Software (ex_request x)) else None)) = if Rte.writing x then slot y 321 (ex_request x) None else None).
 rewrite /Rte.writing (Rte.select x y 9 321 ltac:(vm_compute;repeat split;reflexivity) Width Len Same).
 by case:(active x 76042%num);case:(active x 79019%num).
Qed.
Print Assumptions sepc_ref.
Print Assumptions sepc_dut.
Lemma scause_ref s f : active s 11610%num=true -> active s 19315%num=false ->
 opcode (Store.acc 19145%num s)=O.literal32 f ->
 scause_reference s = if W.permit f s then slot s 322 (O.drive f s) None else None.
Proof.
 move=> Live Clear Code.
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
 pose e31115 := branch (active s (19455%num)) (Some (Trap (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))))) e31112.
 pose e31114 := branch (active s (19449%num)) (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s)))))) e31115.
 pose e31113 := branch (active s (19320%num)) e31114 e31112.
 pose e31111 := branch (active s (19315%num)) e31113 e31112.
 have He31141:e31141 = (if O.same O.RW f then if W.permit O.RW s then (slot s 322 (O.drive O.RW s) None) else None else None) := step_RW s f (slot s 322 (O.drive O.RW s) None) None Code.
 have He31135:e31135 = (if O.same O.RS f then if W.permit O.RS s then (slot s 322 (O.drive O.RS s) e31141) else e31141 else e31141) := step_RS s f (slot s 322 (O.drive O.RS s) e31141) e31141 Code.
 have He31130:e31130 = (if O.same O.RC f then if W.permit O.RC s then (slot s 322 (O.drive O.RC s) e31135) else e31135 else e31135) := step_RC s f (slot s 322 (O.drive O.RC s) e31135) e31135 Code.
 have He31124:e31124 = (if O.same O.RWI f then if W.permit O.RWI s then (slot s 322 (O.drive O.RWI s) e31130) else e31130 else e31130) := step_RWI s f (slot s 322 (O.drive O.RWI s) e31130) e31130 Code.
 have He31118:e31118 = (if O.same O.RSI f then if W.permit O.RSI s then (slot s 322 (O.drive O.RSI s) e31124) else e31124 else e31124) := step_RSI s f (slot s 322 (O.drive O.RSI s) e31124) e31124 Code.
 have He31112:e31112 = (if O.same O.RCI f then if W.permit O.RCI s then (slot s 322 (O.drive O.RCI s) e31118) else e31118 else e31118) := step_RCI s f (slot s 322 (O.drive O.RCI s) e31118) e31118 Code.
 change (branch (active s 11610%num) (branch (active s (19315%num)) e31113 e31112) None = if W.permit f s then slot s 322 (O.drive f s) None else None).
 rewrite Live ?Clear He31112 He31118 He31124 He31130 He31135 He31141. destruct f;reflexivity.
Qed.
Lemma scause_dut x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 active x 77895%num=false ->
 scause_issue x = if Rte.writing x then slot y 322 (ex_request x) None else None.
Proof.
 move=> Width Len Same Clear.
 unfold scause_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset, choose. rewrite ?Clear.
 change ((if active x 76042%num then None else (if Rte.strobe x 9 322 then Some (Software (ex_request x)) else None)) = if Rte.writing x then slot y 322 (ex_request x) None else None).
 rewrite /Rte.writing (Rte.select x y 9 322 ltac:(vm_compute;repeat split;reflexivity) Width Len Same).
 by case:(active x 76042%num);case:(active x 79019%num).
Qed.
Print Assumptions scause_ref.
Print Assumptions scause_dut.
Lemma mcause_ref s f : active s 11610%num=true -> active s 19315%num=false ->
 opcode (Store.acc 19145%num s)=O.literal32 f ->
 mcause_reference s = if W.permit f s then slot s 834 (O.drive f s) None else None.
Proof.
 move=> Live Clear Code.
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
 pose e41342 := branch (active s (19334%num)) (Some (Trap (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))))) e41339.
 pose e41341 := branch (active s (19328%num)) (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s)))))) e41342.
 pose e41340 := branch (active s (19320%num)) e41339 e41341.
 pose e41338 := branch (active s (19315%num)) e41340 e41339.
 have He41370:e41370 = (if O.same O.RW f then if W.permit O.RW s then (slot s 834 (O.drive O.RW s) None) else None else None) := step_RW s f (slot s 834 (O.drive O.RW s) None) None Code.
 have He41364:e41364 = (if O.same O.RS f then if W.permit O.RS s then (slot s 834 (O.drive O.RS s) e41370) else e41370 else e41370) := step_RS s f (slot s 834 (O.drive O.RS s) e41370) e41370 Code.
 have He41359:e41359 = (if O.same O.RC f then if W.permit O.RC s then (slot s 834 (O.drive O.RC s) e41364) else e41364 else e41364) := step_RC s f (slot s 834 (O.drive O.RC s) e41364) e41364 Code.
 have He41353:e41353 = (if O.same O.RWI f then if W.permit O.RWI s then (slot s 834 (O.drive O.RWI s) e41359) else e41359 else e41359) := step_RWI s f (slot s 834 (O.drive O.RWI s) e41359) e41359 Code.
 have He41347:e41347 = (if O.same O.RSI f then if W.permit O.RSI s then (slot s 834 (O.drive O.RSI s) e41353) else e41353 else e41353) := step_RSI s f (slot s 834 (O.drive O.RSI s) e41353) e41353 Code.
 have He41339:e41339 = (if O.same O.RCI f then if W.permit O.RCI s then (slot s 834 (O.drive O.RCI s) e41347) else e41347 else e41347) := step_RCI s f (slot s 834 (O.drive O.RCI s) e41347) e41347 Code.
 change (branch (active s 11610%num) (branch (active s (19315%num)) e41340 e41339) None = if W.permit f s then slot s 834 (O.drive f s) None else None).
 rewrite Live ?Clear He41339 He41347 He41353 He41359 He41364 He41370. destruct f;reflexivity.
Qed.
Lemma mcause_dut x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 active x 77895%num=false ->
 mcause_issue x = if Rte.writing x then slot y 834 (ex_request x) None else None.
Proof.
 move=> Width Len Same Clear.
 unfold mcause_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset, choose. rewrite ?Clear.
 change ((if active x 76042%num then None else (if Rte.strobe x 10 834 then Some (Software (ex_request x)) else None)) = if Rte.writing x then slot y 834 (ex_request x) None else None).
 rewrite /Rte.writing (Rte.select x y 10 834 ltac:(vm_compute;repeat split;reflexivity) Width Len Same).
 by case:(active x 76042%num);case:(active x 79019%num).
Qed.
Print Assumptions mcause_ref.
Print Assumptions mcause_dut.
Lemma mcounteren_ref s f : active s 11610%num=true -> active s 19315%num=false ->
 opcode (Store.acc 19145%num s)=O.literal32 f ->
 mcounteren_reference s = if W.permit f s then slot s 774 (O.drive f s) None else None.
Proof.
 move=> Live Clear Code.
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
 have He31582:e31582 = (if O.same O.RW f then if W.permit O.RW s then (slot s 774 (O.drive O.RW s) None) else None else None) := step_RW s f (slot s 774 (O.drive O.RW s) None) None Code.
 have He31576:e31576 = (if O.same O.RS f then if W.permit O.RS s then (slot s 774 (O.drive O.RS s) e31582) else e31582 else e31582) := step_RS s f (slot s 774 (O.drive O.RS s) e31582) e31582 Code.
 have He31571:e31571 = (if O.same O.RC f then if W.permit O.RC s then (slot s 774 (O.drive O.RC s) e31576) else e31576 else e31576) := step_RC s f (slot s 774 (O.drive O.RC s) e31576) e31576 Code.
 have He31565:e31565 = (if O.same O.RWI f then if W.permit O.RWI s then (slot s 774 (O.drive O.RWI s) e31571) else e31571 else e31571) := step_RWI s f (slot s 774 (O.drive O.RWI s) e31571) e31571 Code.
 have He31559:e31559 = (if O.same O.RSI f then if W.permit O.RSI s then (slot s 774 (O.drive O.RSI s) e31565) else e31565 else e31565) := step_RSI s f (slot s 774 (O.drive O.RSI s) e31565) e31565 Code.
 have He31558:e31558 = (if O.same O.RCI f then if W.permit O.RCI s then (slot s 774 (O.drive O.RCI s) e31559) else e31559 else e31559) := step_RCI s f (slot s 774 (O.drive O.RCI s) e31559) e31559 Code.
 change (branch (active s 11610%num) (e31558) None = if W.permit f s then slot s 774 (O.drive f s) None else None).
 rewrite Live ?Clear He31558 He31559 He31565 He31571 He31576 He31582. destruct f;reflexivity.
Qed.
Lemma mcounteren_dut x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 active x 77895%num=false ->
 mcounteren_issue x = if Rte.writing x then slot y 774 (ex_request x) None else None.
Proof.
 move=> Width Len Same Clear.
 unfold mcounteren_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. rewrite ?Clear.
 change ((if active x 76042%num then None else (if Rte.strobe x 10 774 then Some (Software (ex_request x)) else None)) = if Rte.writing x then slot y 774 (ex_request x) None else None).
 rewrite /Rte.writing (Rte.select x y 10 774 ltac:(vm_compute;repeat split;reflexivity) Width Len Same).
 by case:(active x 76042%num);case:(active x 79019%num).
Qed.
Print Assumptions mcounteren_ref.
Print Assumptions mcounteren_dut.
End CSRPortTrapRoute.
