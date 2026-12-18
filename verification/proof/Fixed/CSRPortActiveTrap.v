From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances.

From NutFixed Require Import CSRPortArithmetic CSRPortALU CSRPortDecode CSRPortActivity CSRPortData CSRPortWrites CSRPortTrapLogic CSRPortWindow CSRPortRequestsTrap.
Import CSRPortArithmetic.CSRPortArithmetic CSRPortALU.CSRPortALU CSRPortDecode.CSRPortDecode CSRPortActivity.CSRPortActivity CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
From NutFixed Require Import CSRPortTrap.
Module ActiveTrap.
Import CSRPortTrapIntent CSRPortTrapRelaxed.
(* Keep the nested reference decoder lets shared when reducing its write enable. *)
Definition sepc_enabled (s:Store.t) (b:bool) : option command :=
 let e45395 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op0 s))) None in
 let e45394 := branch (active s (30706%num)) e45395 None in
 let e45393 := branch (active s (30666%num)) e45394 None in
 let e45387 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e45393 None in
 let e45391 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op1 s))) e45387 in
 let e45390 := branch (active s (28545%num)) e45391 e45387 in
 let e45389 := branch (active s (28538%num)) e45390 e45387 in
 let e45388 := branch (active s (28500%num)) e45389 e45387 in
 let e45381 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e45388 e45387 in
 let e45385 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op2 s))) e45381 in
 let e45384 := branch (active s (26375%num)) e45385 e45381 in
 let e45383 := branch (active s (26368%num)) e45384 e45381 in
 let e45382 := branch (active s (26329%num)) e45383 e45381 in
 let e45376 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e45382 e45381 in
 let e45379 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op3 s))) e45376 in
 let e45378 := branch (active s (24168%num)) e45379 e45376 in
 let e45377 := branch (active s (24129%num)) e45378 e45376 in
 let e45370 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e45377 e45376 in
 let e45374 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op4 s))) e45370 in
 let e45373 := branch (active s (22008%num)) e45374 e45370 in
 let e45372 := branch (active s (22003%num)) e45373 e45370 in
 let e45371 := branch (active s (21965%num)) e45372 e45370 in
 let e45364 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e45371 e45370 in
 let e45368 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321)))) (Some (Software (op5 s))) e45364 in
 let e45367 := branch (active s (19676%num)) e45368 e45364 in
 let e45366 := branch (active s (19670%num)) e45367 e45364 in
 let e45365 := branch (active s (19631%num)) e45366 e45364 in
 let e45360 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e45365 e45364 in
 let e45363 := branch (active s (19455%num)) (Some (Trap (Store.acc (19147%num) s))) e45360 in
 let e45362 := branch (active s (19449%num)) (Some (Trap (Store.acc (19147%num) s))) e45363 in
 let e45361 := branch (active s (19320%num)) e45362 e45360 in
 let e45359 := branch (active s (19315%num)) e45361 e45360 in
 let e45358 := branch b e45359 None in
 e45358.

Definition scause_enabled (s:Store.t) (b:bool) : option command :=
 let e31149 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op0 s))) None in
 let e31148 := branch (active s (30706%num)) e31149 None in
 let e31147 := branch (active s (30666%num)) e31148 None in
 let e31141 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31147 None in
 let e31145 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op1 s))) e31141 in
 let e31144 := branch (active s (28545%num)) e31145 e31141 in
 let e31143 := branch (active s (28538%num)) e31144 e31141 in
 let e31142 := branch (active s (28500%num)) e31143 e31141 in
 let e31135 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31142 e31141 in
 let e31139 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op2 s))) e31135 in
 let e31138 := branch (active s (26375%num)) e31139 e31135 in
 let e31137 := branch (active s (26368%num)) e31138 e31135 in
 let e31136 := branch (active s (26329%num)) e31137 e31135 in
 let e31130 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31136 e31135 in
 let e31133 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op3 s))) e31130 in
 let e31132 := branch (active s (24168%num)) e31133 e31130 in
 let e31131 := branch (active s (24129%num)) e31132 e31130 in
 let e31124 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31131 e31130 in
 let e31128 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op4 s))) e31124 in
 let e31127 := branch (active s (22008%num)) e31128 e31124 in
 let e31126 := branch (active s (22003%num)) e31127 e31124 in
 let e31125 := branch (active s (21965%num)) e31126 e31124 in
 let e31118 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31125 e31124 in
 let e31122 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op5 s))) e31118 in
 let e31121 := branch (active s (19676%num)) e31122 e31118 in
 let e31120 := branch (active s (19670%num)) e31121 e31118 in
 let e31119 := branch (active s (19631%num)) e31120 e31118 in
 let e31112 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31119 e31118 in
 let e31115 := branch (active s (19455%num)) (Some (Trap (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))))) e31112 in
 let e31114 := branch (active s (19449%num)) (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s)))))) e31115 in
 let e31113 := branch (active s (19320%num)) e31114 e31112 in
 let e31111 := branch (active s (19315%num)) e31113 e31112 in
 let e31110 := branch b e31111 None in
 e31110.

Definition mcause_enabled (s:Store.t) (b:bool) : option command :=
 let e41378 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op0 s))) None in
 let e41377 := branch (active s (30706%num)) e41378 None in
 let e41376 := branch (active s (30666%num)) e41377 None in
 let e41370 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41376 None in
 let e41374 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op1 s))) e41370 in
 let e41373 := branch (active s (28545%num)) e41374 e41370 in
 let e41372 := branch (active s (28538%num)) e41373 e41370 in
 let e41371 := branch (active s (28500%num)) e41372 e41370 in
 let e41364 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41371 e41370 in
 let e41368 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op2 s))) e41364 in
 let e41367 := branch (active s (26375%num)) e41368 e41364 in
 let e41366 := branch (active s (26368%num)) e41367 e41364 in
 let e41365 := branch (active s (26329%num)) e41366 e41364 in
 let e41359 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41365 e41364 in
 let e41362 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op3 s))) e41359 in
 let e41361 := branch (active s (24168%num)) e41362 e41359 in
 let e41360 := branch (active s (24129%num)) e41361 e41359 in
 let e41353 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41360 e41359 in
 let e41357 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op4 s))) e41353 in
 let e41356 := branch (active s (22008%num)) e41357 e41353 in
 let e41355 := branch (active s (22003%num)) e41356 e41353 in
 let e41354 := branch (active s (21965%num)) e41355 e41353 in
 let e41347 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41354 e41353 in
 let e41351 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op5 s))) e41347 in
 let e41350 := branch (active s (19676%num)) e41351 e41347 in
 let e41349 := branch (active s (19670%num)) e41350 e41347 in
 let e41348 := branch (active s (19631%num)) e41349 e41347 in
 let e41339 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41348 e41347 in
 let e41342 := branch (active s (19334%num)) (Some (Trap (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))))) e41339 in
 let e41341 := branch (active s (19328%num)) (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s)))))) e41342 in
 let e41340 := branch (active s (19320%num)) e41339 e41341 in
 let e41338 := branch (active s (19315%num)) e41340 e41339 in
 let e41337 := branch b e41338 None in
 e41337.

Definition mcounteren_enabled (s:Store.t) (b:bool) : option command :=
 let e31590 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op0 s))) None in
 let e31589 := branch (active s (30706%num)) e31590 None in
 let e31588 := branch (active s (30666%num)) e31589 None in
 let e31582 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31588 None in
 let e31586 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op1 s))) e31582 in
 let e31585 := branch (active s (28545%num)) e31586 e31582 in
 let e31584 := branch (active s (28538%num)) e31585 e31582 in
 let e31583 := branch (active s (28500%num)) e31584 e31582 in
 let e31576 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31583 e31582 in
 let e31580 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op2 s))) e31576 in
 let e31579 := branch (active s (26375%num)) e31580 e31576 in
 let e31578 := branch (active s (26368%num)) e31579 e31576 in
 let e31577 := branch (active s (26329%num)) e31578 e31576 in
 let e31571 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31577 e31576 in
 let e31574 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op3 s))) e31571 in
 let e31573 := branch (active s (24168%num)) e31574 e31571 in
 let e31572 := branch (active s (24129%num)) e31573 e31571 in
 let e31565 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31572 e31571 in
 let e31569 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op4 s))) e31565 in
 let e31568 := branch (active s (22008%num)) e31569 e31565 in
 let e31567 := branch (active s (22003%num)) e31568 e31565 in
 let e31566 := branch (active s (21965%num)) e31567 e31565 in
 let e31559 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31566 e31565 in
 let e31563 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774)))) (Some (Software (op5 s))) e31559 in
 let e31562 := branch (active s (19676%num)) e31563 e31559 in
 let e31561 := branch (active s (19670%num)) e31562 e31559 in
 let e31560 := branch (active s (19631%num)) e31561 e31559 in
 let e31558 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31560 e31559 in
 let e31557 := branch b e31558 None in
 e31557.

Lemma silence q s : inactive q s -> RequestsTrap.issue q s.
Proof.
 move=> [Ref Idle].
 have Rsepc : sepc_reference s = None.
 { change (sepc_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dsepc : previous q sepc_issue = None.
 { destruct q as [x|]; last reflexivity. change (sepc_issue x = None).
   unfold sepc_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     unfold choose. rewrite Trap.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rscause : scause_reference s = None.
 { change (scause_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dscause : previous q scause_issue = None.
 { destruct q as [x|]; last reflexivity. change (scause_issue x = None).
   unfold scause_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     unfold choose. rewrite Trap.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rmcause : mcause_reference s = None.
 { change (mcause_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dmcause : previous q mcause_issue = None.
 { destruct q as [x|]; last reflexivity. change (mcause_issue x = None).
   unfold mcause_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     unfold choose. rewrite Trap.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rmcounteren : mcounteren_reference s = None.
 { change (mcounteren_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dmcounteren : previous q mcounteren_issue = None.
 { destruct q as [x|]; last reflexivity. change (mcounteren_issue x = None).
   unfold mcounteren_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 unfold RequestsTrap.issue.
 split; first (rewrite Rsepc; left; exact Dsepc).
 split; first (rewrite Rscause; left; exact Dscause).
 split; first (rewrite Rmcause; left; exact Dmcause).
 (rewrite Rmcounteren; left; exact Dmcounteren).
Qed.
Definition active_protocol := protocol RequestsTrap.issue.
Theorem lo_assert_backend_wbu_checker_checker_assert_62_25_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_62_25 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_62_25_requests choices inputs result Run Assumptions
   (restore_issue RequestsTrap.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_62_25_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_60_27_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_60_27 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_60_27_requests choices inputs result Run Assumptions
   (restore_issue RequestsTrap.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_60_27_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_55_32_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_55_32 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_55_32_requests choices inputs result Run Assumptions
   (restore_issue RequestsTrap.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_55_32_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_51_36_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_51_36 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsTrap.lo_assert_backend_wbu_checker_checker_assert_51_36_requests choices inputs result Run Assumptions
   (restore_issue RequestsTrap.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_51_36_active.
End ActiveTrap.
From NutFixed Require Import CSRPortGuard CSRPortGuardIntent CSRPortGuardPolicy.
Module ActiveGuard.
Import CSRPortGuardIntent.Instructions CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortGuardRelaxed.
(* Keep the nested reference decoder lets shared when reducing its write enable. *)
Definition mepc_enabled (s:Store.t) (b:bool) : option command :=
 let e45177 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op0 s))) None in
 let e45176 := branch (active s (30706%num)) e45177 None in
 let e45175 := branch (active s (30666%num)) e45176 None in
 let e45169 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e45175 None in
 let e45173 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op1 s))) e45169 in
 let e45172 := branch (active s (28545%num)) e45173 e45169 in
 let e45171 := branch (active s (28538%num)) e45172 e45169 in
 let e45170 := branch (active s (28500%num)) e45171 e45169 in
 let e45163 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e45170 e45169 in
 let e45167 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op2 s))) e45163 in
 let e45166 := branch (active s (26375%num)) e45167 e45163 in
 let e45165 := branch (active s (26368%num)) e45166 e45163 in
 let e45164 := branch (active s (26329%num)) e45165 e45163 in
 let e45158 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e45164 e45163 in
 let e45161 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op3 s))) e45158 in
 let e45160 := branch (active s (24168%num)) e45161 e45158 in
 let e45159 := branch (active s (24129%num)) e45160 e45158 in
 let e45152 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e45159 e45158 in
 let e45156 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op4 s))) e45152 in
 let e45155 := branch (active s (22008%num)) e45156 e45152 in
 let e45154 := branch (active s (22003%num)) e45155 e45152 in
 let e45153 := branch (active s (21965%num)) e45154 e45152 in
 let e45146 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e45153 e45152 in
 let e45150 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op5 s))) e45146 in
 let e45149 := branch (active s (19676%num)) e45150 e45146 in
 let e45148 := branch (active s (19670%num)) e45149 e45146 in
 let e45147 := branch (active s (19631%num)) e45148 e45146 in
 let e45136 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e45147 e45146 in
 let e45139 := branch (active s (19334%num)) (Some (Trap (Store.acc (19147%num) s))) e45136 in
 let e45138 := branch (active s (19328%num)) (Some (Trap (Store.acc (19147%num) s))) e45139 in
 let e45137 := branch (active s (19320%num)) e45136 e45138 in
 let e45135 := branch (active s (19315%num)) e45137 e45136 in
 let e45134 := branch b e45135 None in
 e45134.

Definition mtvec_enabled (s:Store.t) (b:bool) : option command :=
 let e41525 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op0 s))) None in
 let e41524 := branch (active s (30706%num)) e41525 None in
 let e41523 := branch (active s (30666%num)) e41524 None in
 let e41517 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41523 None in
 let e41521 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op1 s))) e41517 in
 let e41520 := branch (active s (28545%num)) e41521 e41517 in
 let e41519 := branch (active s (28538%num)) e41520 e41517 in
 let e41518 := branch (active s (28500%num)) e41519 e41517 in
 let e41511 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41518 e41517 in
 let e41515 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op2 s))) e41511 in
 let e41514 := branch (active s (26375%num)) e41515 e41511 in
 let e41513 := branch (active s (26368%num)) e41514 e41511 in
 let e41512 := branch (active s (26329%num)) e41513 e41511 in
 let e41506 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41512 e41511 in
 let e41509 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op3 s))) e41506 in
 let e41508 := branch (active s (24168%num)) e41509 e41506 in
 let e41507 := branch (active s (24129%num)) e41508 e41506 in
 let e41500 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41507 e41506 in
 let e41504 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op4 s))) e41500 in
 let e41503 := branch (active s (22008%num)) e41504 e41500 in
 let e41502 := branch (active s (22003%num)) e41503 e41500 in
 let e41501 := branch (active s (21965%num)) e41502 e41500 in
 let e41494 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41501 e41500 in
 let e41498 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op5 s))) e41494 in
 let e41497 := branch (active s (19676%num)) e41498 e41494 in
 let e41496 := branch (active s (19670%num)) e41497 e41494 in
 let e41495 := branch (active s (19631%num)) e41496 e41494 in
 let e41493 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41495 e41494 in
 let e41492 := branch b e41493 None in
 e41492.

Definition mideleg_enabled (s:Store.t) (b:bool) : option command :=
 let e30746 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op0 s))) None in
 let e30745 := branch (active s (30706%num)) e30746 None in
 let e30744 := branch (active s (30666%num)) e30745 None in
 let e30738 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e30744 None in
 let e30742 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op1 s))) e30738 in
 let e30741 := branch (active s (28545%num)) e30742 e30738 in
 let e30740 := branch (active s (28538%num)) e30741 e30738 in
 let e30739 := branch (active s (28500%num)) e30740 e30738 in
 let e30732 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e30739 e30738 in
 let e30736 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op2 s))) e30732 in
 let e30735 := branch (active s (26375%num)) e30736 e30732 in
 let e30734 := branch (active s (26368%num)) e30735 e30732 in
 let e30733 := branch (active s (26329%num)) e30734 e30732 in
 let e30727 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e30733 e30732 in
 let e30730 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op3 s))) e30727 in
 let e30729 := branch (active s (24168%num)) e30730 e30727 in
 let e30728 := branch (active s (24129%num)) e30729 e30727 in
 let e30721 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e30728 e30727 in
 let e30725 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op4 s))) e30721 in
 let e30724 := branch (active s (22008%num)) e30725 e30721 in
 let e30723 := branch (active s (22003%num)) e30724 e30721 in
 let e30722 := branch (active s (21965%num)) e30723 e30721 in
 let e30715 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e30722 e30721 in
 let e30719 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op5 s))) e30715 in
 let e30718 := branch (active s (19676%num)) e30719 e30715 in
 let e30717 := branch (active s (19670%num)) e30718 e30715 in
 let e30716 := branch (active s (19631%num)) e30717 e30715 in
 let e30714 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e30716 e30715 in
 let e30713 := branch b e30714 None in
 e30713.

Definition medeleg_enabled (s:Store.t) (b:bool) : option command :=
 let e30810 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op0 s))) None in
 let e30809 := branch (active s (30706%num)) e30810 None in
 let e30808 := branch (active s (30666%num)) e30809 None in
 let e30802 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e30808 None in
 let e30806 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op1 s))) e30802 in
 let e30805 := branch (active s (28545%num)) e30806 e30802 in
 let e30804 := branch (active s (28538%num)) e30805 e30802 in
 let e30803 := branch (active s (28500%num)) e30804 e30802 in
 let e30796 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e30803 e30802 in
 let e30800 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op2 s))) e30796 in
 let e30799 := branch (active s (26375%num)) e30800 e30796 in
 let e30798 := branch (active s (26368%num)) e30799 e30796 in
 let e30797 := branch (active s (26329%num)) e30798 e30796 in
 let e30791 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e30797 e30796 in
 let e30794 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op3 s))) e30791 in
 let e30793 := branch (active s (24168%num)) e30794 e30791 in
 let e30792 := branch (active s (24129%num)) e30793 e30791 in
 let e30785 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e30792 e30791 in
 let e30789 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op4 s))) e30785 in
 let e30788 := branch (active s (22008%num)) e30789 e30785 in
 let e30787 := branch (active s (22003%num)) e30788 e30785 in
 let e30786 := branch (active s (21965%num)) e30787 e30785 in
 let e30779 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e30786 e30785 in
 let e30783 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op5 s))) e30779 in
 let e30782 := branch (active s (19676%num)) e30783 e30779 in
 let e30781 := branch (active s (19670%num)) e30782 e30779 in
 let e30780 := branch (active s (19631%num)) e30781 e30779 in
 let e30778 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e30780 e30779 in
 let e30777 := branch b e30778 None in
 e30777.

Lemma silence q s : inactive q s -> RequestsGuard.issue q s.
Proof.
 move=> [Ref Idle].
 have Rmepc : mepc_reference s = None.
 { change (mepc_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dmepc : previous q mepc_issue = None.
 { destruct q as [x|]; last reflexivity. change (mepc_issue x = None).
   unfold mepc_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     unfold choose. rewrite Trap.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rmtvec : mtvec_reference s = None.
 { change (mtvec_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dmtvec : previous q mtvec_issue = None.
 { destruct q as [x|]; last reflexivity. change (mtvec_issue x = None).
   unfold mtvec_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rmideleg : mideleg_reference s = None.
 { change (mideleg_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dmideleg : previous q mideleg_issue = None.
 { destruct q as [x|]; last reflexivity. change (mideleg_issue x = None).
   unfold mideleg_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rmedeleg : medeleg_reference s = None.
 { change (medeleg_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dmedeleg : previous q medeleg_issue = None.
 { destruct q as [x|]; last reflexivity. change (medeleg_issue x = None).
   unfold medeleg_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|[Write [IP [Trap [Data [Addr [U [S M]]]]]]]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 unfold RequestsGuard.issue.
 split; first (rewrite Rmepc; left; split; [exact Dmepc|destruct q; exact I]).
 split; first (rewrite Rmtvec; left; split; [exact Dmtvec|destruct q; exact I]).
 split; first (rewrite Rmideleg; left; split; [exact Dmideleg|destruct q; exact I]).
 (rewrite Rmedeleg; left; split; [exact Dmedeleg|destruct q; exact I]).
Qed.
Definition active_protocol := protocol RequestsGuard.issue.
Theorem lo_assert_backend_wbu_checker_checker_assert_54_33_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_54_33_requests choices inputs result Run Assumptions
   (restore_issue RequestsGuard.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_54_33_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_50_37_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_50_37_requests choices inputs result Run Assumptions
   (restore_issue RequestsGuard.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_50_37_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_58_29_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_58_29 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_58_29_requests choices inputs result Run Assumptions
   (restore_issue RequestsGuard.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_58_29_active.
Theorem lo_assert_backend_wbu_checker_checker_assert_57_30_active : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 active_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 exact (RequestsGuard.lo_assert_backend_wbu_checker_checker_assert_57_30_requests choices inputs result Run Assumptions
   (restore_issue RequestsGuard.issue silence choices inputs result Run Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_57_30_active.
End ActiveGuard.
