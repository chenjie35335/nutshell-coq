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
From NutFixed Require Import CSRPortIRQCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortIRQPorts CSRPortIRQMasks CSRPortIRQPolicy.
From NutFixed Require Import CSRPortIRQIntent CSRPortCommand CSRPortWritePolicy CSRPortOpcode.
Module CSRPortIRQRoute.
Import CSRPortIRQInstructions CSRPortIRQPolicy CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.
Module W:=CSRPortWritePolicy.CSRPortWritePolicy.
Module O:=CSRPortOpcode.CSRPortOpcode.
Module Q:=CSRPortCommand.CSRPortCommand.
Definition switch s n k (r:request) (base:option command) :=
 if W.hit s n then Some (Access k r) else base.
Definition strobe x w n :=
 ~~is_zero (run_binop Band 1 1 (Store.acc 79019%num x)
   (run_binop (Bcomp Beq) 12 w (Store.acc 78898%num x) (literal w (from_nat w n)))).
Lemma select x y w n :
 W.code w n -> size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 strobe x w n = (active x 79019%num && W.hit y n).
Proof.
 move=> Ok Width Length Same.
 unfold strobe. rewrite Same (W.address _ _ _ Ok Length).
 have Len:size (run_binop (Bcomp Beq) 12 12 (Store.acc 19671%num y) (literal 12 (from_nat 12 n))) = 1.
 { unfold run_binop. by rewrite dut_fit_uint_low size_low. }
 exact (W.band _ _ Width Len).
Qed.
Definition writing x := ~~active x 76042%num && active x 79019%num.
Lemma selected_address s n : size (Store.acc 19671%num s) = 12 ->
 W.hit s n = true -> Store.acc 19671%num s = from_nat 12 n.
Proof.
 move=> Len. rewrite /W.hit /testR /literal size_from_nat subnn zext0.
 set a := Store.acc 19671%num s. set b:=from_nat 12 n.
 have B:size b = 12 by rewrite /b size_from_nat.
 change (~~is_zero (LoCircuit.LoCircuit.fit (Fuint 1)
 [::zext (maxn (size a) (size b)-size a) a == zext (maxn (size a) (size b)-size b) b]) = true -> a=b).
 change (size a = 12) in Len. rewrite Len B maxnn subnn !zext0.
 case Eq:(a==b); first by move=> _;exact (eqP Eq). discriminate.
Qed.
Import CSRPortIRQPolicy.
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
Definition satp_slot s r base := switch s 384 Satp r (base).
Lemma satp_ref s f : active s 11610%num=true -> opcode (Store.acc 19145%num s)=O.literal32 f ->
 satp_reference s = if W.permit f s then satp_slot s (O.drive f s) None else None.
Proof.
 move=> Live Code.
 pose e30939 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op0 s))) None.
 pose e30938 := branch (active s (30706%num)) e30939 None.
 pose e30937 := branch (active s (30666%num)) e30938 None.
 pose e30931 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e30937 None.
 pose e30935 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op1 s))) e30931.
 pose e30934 := branch (active s (28545%num)) e30935 e30931.
 pose e30933 := branch (active s (28538%num)) e30934 e30931.
 pose e30932 := branch (active s (28500%num)) e30933 e30931.
 pose e30925 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e30932 e30931.
 pose e30929 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op2 s))) e30925.
 pose e30928 := branch (active s (26375%num)) e30929 e30925.
 pose e30927 := branch (active s (26368%num)) e30928 e30925.
 pose e30926 := branch (active s (26329%num)) e30927 e30925.
 pose e30920 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e30926 e30925.
 pose e30923 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op3 s))) e30920.
 pose e30922 := branch (active s (24168%num)) e30923 e30920.
 pose e30921 := branch (active s (24129%num)) e30922 e30920.
 pose e30914 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e30921 e30920.
 pose e30918 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op4 s))) e30914.
 pose e30917 := branch (active s (22008%num)) e30918 e30914.
 pose e30916 := branch (active s (22003%num)) e30917 e30914.
 pose e30915 := branch (active s (21965%num)) e30916 e30914.
 pose e30908 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e30915 e30914.
 pose e30912 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op5 s))) e30908.
 pose e30911 := branch (active s (19676%num)) e30912 e30908.
 pose e30910 := branch (active s (19670%num)) e30911 e30908.
 pose e30909 := branch (active s (19631%num)) e30910 e30908.
 pose e30907 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e30909 e30908.
 have He30931:e30931 = (if O.same O.RW f then if W.permit O.RW s then (satp_slot s (O.drive O.RW s) None) else None else None) := step_RW s f (satp_slot s (O.drive O.RW s) None) None Code.
 have He30925:e30925 = (if O.same O.RS f then if W.permit O.RS s then (satp_slot s (O.drive O.RS s) e30931) else e30931 else e30931) := step_RS s f (satp_slot s (O.drive O.RS s) e30931) e30931 Code.
 have He30920:e30920 = (if O.same O.RC f then if W.permit O.RC s then (satp_slot s (O.drive O.RC s) e30925) else e30925 else e30925) := step_RC s f (satp_slot s (O.drive O.RC s) e30925) e30925 Code.
 have He30914:e30914 = (if O.same O.RWI f then if W.permit O.RWI s then (satp_slot s (O.drive O.RWI s) e30920) else e30920 else e30920) := step_RWI s f (satp_slot s (O.drive O.RWI s) e30920) e30920 Code.
 have He30908:e30908 = (if O.same O.RSI f then if W.permit O.RSI s then (satp_slot s (O.drive O.RSI s) e30914) else e30914 else e30914) := step_RSI s f (satp_slot s (O.drive O.RSI s) e30914) e30914 Code.
 have He30907:e30907 = (if O.same O.RCI f then if W.permit O.RCI s then (satp_slot s (O.drive O.RCI s) e30908) else e30908 else e30908) := step_RCI s f (satp_slot s (O.drive O.RCI s) e30908) e30908 Code.
 change (branch (active s 11610%num) e30907 None = if W.permit f s then satp_slot s (O.drive f s) None else None).
 rewrite Live He30907 He30908 He30914 He30920 He30925 He30931. destruct f;reflexivity.
Qed.
Lemma satp_dut x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 Store.acc 78923%num x=Store.acc 79019%num x ->
 satp_issue x = if writing x then satp_slot y (ex_request x) None else None.
Proof.
 move=> Width Len Same IP.
 change ((if active x 76042%num then None else (if strobe x 9 384 then Some (Access Satp (ex_request x)) else (None))) = if writing x then satp_slot y (ex_request x) None else None).
 rewrite /writing (select x y 9 384 ltac:(vm_compute; repeat split; reflexivity) Width Len Same). by case:(active x 76042%num);case:(active x 79019%num).
Qed.
Print Assumptions satp_ref.
Print Assumptions satp_dut.
Definition misa_slot s r base := switch s 769 Misa r (base).
Lemma misa_ref s f : active s 11610%num=true -> opcode (Store.acc 19145%num s)=O.literal32 f ->
 misa_reference s = if W.permit f s then misa_slot s (O.drive f s) None else None.
Proof.
 move=> Live Code.
 pose e41685 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op0 s))) None.
 pose e41684 := branch (active s (30706%num)) e41685 None.
 pose e41683 := branch (active s (30666%num)) e41684 None.
 pose e41677 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41683 None.
 pose e41681 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op1 s))) e41677.
 pose e41680 := branch (active s (28545%num)) e41681 e41677.
 pose e41679 := branch (active s (28538%num)) e41680 e41677.
 pose e41678 := branch (active s (28500%num)) e41679 e41677.
 pose e41671 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41678 e41677.
 pose e41675 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op2 s))) e41671.
 pose e41674 := branch (active s (26375%num)) e41675 e41671.
 pose e41673 := branch (active s (26368%num)) e41674 e41671.
 pose e41672 := branch (active s (26329%num)) e41673 e41671.
 pose e41666 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41672 e41671.
 pose e41669 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op3 s))) e41666.
 pose e41668 := branch (active s (24168%num)) e41669 e41666.
 pose e41667 := branch (active s (24129%num)) e41668 e41666.
 pose e41660 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41667 e41666.
 pose e41664 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op4 s))) e41660.
 pose e41663 := branch (active s (22008%num)) e41664 e41660.
 pose e41662 := branch (active s (22003%num)) e41663 e41660.
 pose e41661 := branch (active s (21965%num)) e41662 e41660.
 pose e41654 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41661 e41660.
 pose e41658 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op5 s))) e41654.
 pose e41657 := branch (active s (19676%num)) e41658 e41654.
 pose e41656 := branch (active s (19670%num)) e41657 e41654.
 pose e41655 := branch (active s (19631%num)) e41656 e41654.
 pose e41653 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41655 e41654.
 have He41677:e41677 = (if O.same O.RW f then if W.permit O.RW s then (misa_slot s (O.drive O.RW s) None) else None else None) := step_RW s f (misa_slot s (O.drive O.RW s) None) None Code.
 have He41671:e41671 = (if O.same O.RS f then if W.permit O.RS s then (misa_slot s (O.drive O.RS s) e41677) else e41677 else e41677) := step_RS s f (misa_slot s (O.drive O.RS s) e41677) e41677 Code.
 have He41666:e41666 = (if O.same O.RC f then if W.permit O.RC s then (misa_slot s (O.drive O.RC s) e41671) else e41671 else e41671) := step_RC s f (misa_slot s (O.drive O.RC s) e41671) e41671 Code.
 have He41660:e41660 = (if O.same O.RWI f then if W.permit O.RWI s then (misa_slot s (O.drive O.RWI s) e41666) else e41666 else e41666) := step_RWI s f (misa_slot s (O.drive O.RWI s) e41666) e41666 Code.
 have He41654:e41654 = (if O.same O.RSI f then if W.permit O.RSI s then (misa_slot s (O.drive O.RSI s) e41660) else e41660 else e41660) := step_RSI s f (misa_slot s (O.drive O.RSI s) e41660) e41660 Code.
 have He41653:e41653 = (if O.same O.RCI f then if W.permit O.RCI s then (misa_slot s (O.drive O.RCI s) e41654) else e41654 else e41654) := step_RCI s f (misa_slot s (O.drive O.RCI s) e41654) e41654 Code.
 change (branch (active s 11610%num) e41653 None = if W.permit f s then misa_slot s (O.drive f s) None else None).
 rewrite Live He41653 He41654 He41660 He41666 He41671 He41677. destruct f;reflexivity.
Qed.
Lemma misa_dut x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 Store.acc 78923%num x=Store.acc 79019%num x ->
 misa_issue x = if writing x then misa_slot y (ex_request x) None else None.
Proof.
 move=> Width Len Same IP.
 change ((if active x 76042%num then None else (if strobe x 10 769 then Some (Access Misa (ex_request x)) else (None))) = if writing x then misa_slot y (ex_request x) None else None).
 rewrite /writing (select x y 10 769 ltac:(vm_compute; repeat split; reflexivity) Width Len Same). by case:(active x 76042%num);case:(active x 79019%num).
Qed.
Print Assumptions misa_ref.
Print Assumptions misa_dut.
Definition sie_slot s r base := switch s 260 Supervisor r (switch s 772 MachineEnable r (base)).
Lemma sie_ref s f : active s 11610%num=true -> opcode (Store.acc 19145%num s)=O.literal32 f ->
 sie_reference s = if W.permit f s then sie_slot s (O.drive f s) None else None.
Proof.
 move=> Live Code.
 pose e41594 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op0 s))) None.
 pose e41593 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op0 s))) e41594.
 pose e41592 := branch (active s (30706%num)) e41593 None.
 pose e41591 := branch (active s (30666%num)) e41592 None.
 pose e41583 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41591 None.
 pose e41588 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op1 s))) e41583.
 pose e41587 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op1 s))) e41588.
 pose e41586 := branch (active s (28545%num)) e41587 e41583.
 pose e41585 := branch (active s (28538%num)) e41586 e41583.
 pose e41584 := branch (active s (28500%num)) e41585 e41583.
 pose e41575 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41584 e41583.
 pose e41580 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op2 s))) e41575.
 pose e41579 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op2 s))) e41580.
 pose e41578 := branch (active s (26375%num)) e41579 e41575.
 pose e41577 := branch (active s (26368%num)) e41578 e41575.
 pose e41576 := branch (active s (26329%num)) e41577 e41575.
 pose e41568 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41576 e41575.
 pose e41572 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op3 s))) e41568.
 pose e41571 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op3 s))) e41572.
 pose e41570 := branch (active s (24168%num)) e41571 e41568.
 pose e41569 := branch (active s (24129%num)) e41570 e41568.
 pose e41560 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41569 e41568.
 pose e41565 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op4 s))) e41560.
 pose e41564 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op4 s))) e41565.
 pose e41563 := branch (active s (22008%num)) e41564 e41560.
 pose e41562 := branch (active s (22003%num)) e41563 e41560.
 pose e41561 := branch (active s (21965%num)) e41562 e41560.
 pose e41552 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41561 e41560.
 pose e41557 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op5 s))) e41552.
 pose e41556 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op5 s))) e41557.
 pose e41555 := branch (active s (19676%num)) e41556 e41552.
 pose e41554 := branch (active s (19670%num)) e41555 e41552.
 pose e41553 := branch (active s (19631%num)) e41554 e41552.
 pose e41551 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41553 e41552.
 have He41583:e41583 = (if O.same O.RW f then if W.permit O.RW s then (sie_slot s (O.drive O.RW s) None) else None else None) := step_RW s f (sie_slot s (O.drive O.RW s) None) None Code.
 have He41575:e41575 = (if O.same O.RS f then if W.permit O.RS s then (sie_slot s (O.drive O.RS s) e41583) else e41583 else e41583) := step_RS s f (sie_slot s (O.drive O.RS s) e41583) e41583 Code.
 have He41568:e41568 = (if O.same O.RC f then if W.permit O.RC s then (sie_slot s (O.drive O.RC s) e41575) else e41575 else e41575) := step_RC s f (sie_slot s (O.drive O.RC s) e41575) e41575 Code.
 have He41560:e41560 = (if O.same O.RWI f then if W.permit O.RWI s then (sie_slot s (O.drive O.RWI s) e41568) else e41568 else e41568) := step_RWI s f (sie_slot s (O.drive O.RWI s) e41568) e41568 Code.
 have He41552:e41552 = (if O.same O.RSI f then if W.permit O.RSI s then (sie_slot s (O.drive O.RSI s) e41560) else e41560 else e41560) := step_RSI s f (sie_slot s (O.drive O.RSI s) e41560) e41560 Code.
 have He41551:e41551 = (if O.same O.RCI f then if W.permit O.RCI s then (sie_slot s (O.drive O.RCI s) e41552) else e41552 else e41552) := step_RCI s f (sie_slot s (O.drive O.RCI s) e41552) e41552 Code.
 change (branch (active s 11610%num) e41551 None = if W.permit f s then sie_slot s (O.drive f s) None else None).
 rewrite Live He41551 He41552 He41560 He41568 He41575 He41583. destruct f;reflexivity.
Qed.
Lemma sie_dut x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 Store.acc 78923%num x=Store.acc 79019%num x ->
 sie_issue x = if writing x then sie_slot y (ex_request x) None else None.
Proof.
 move=> Width Len Same IP.
 change ((if active x 76042%num then None else (if strobe x 10 772 then Some (Access MachineEnable (ex_request x)) else (if strobe x 9 260 then Some (Access Supervisor (ex_request x)) else (None)))) = if writing x then sie_slot y (ex_request x) None else None).
 rewrite /writing (select x y 9 260 ltac:(vm_compute; repeat split; reflexivity) Width Len Same) (select x y 10 772 ltac:(vm_compute; repeat split; reflexivity) Width Len Same). case:(active x 76042%num);first reflexivity.
 case:(active x 79019%num);last reflexivity.
 unfold sie_slot,switch. case S:(W.hit y 260);case M:(W.hit y 772);try reflexivity.
 have E:=Logic.eq_trans (Logic.eq_sym (selected_address y 260 Len S)) (selected_address y 772 Len M).
 discriminate E.
Qed.
Print Assumptions sie_ref.
Print Assumptions sie_dut.
Definition sip_slot s r base := switch s 324 Supervisor r (switch s 836 MachinePending r (base)).
Lemma sip_ref s f : active s 11610%num=true -> opcode (Store.acc 19145%num s)=O.literal32 f ->
 sip_reference s = if W.permit f s then sip_slot s (O.drive f s) None else None.
Proof.
 move=> Live Code.
 pose e41279 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op0 s))) None.
 pose e41278 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op0 s))) e41279.
 pose e41277 := branch (active s (30706%num)) e41278 None.
 pose e41276 := branch (active s (30666%num)) e41277 None.
 pose e41268 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41276 None.
 pose e41273 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op1 s))) e41268.
 pose e41272 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op1 s))) e41273.
 pose e41271 := branch (active s (28545%num)) e41272 e41268.
 pose e41270 := branch (active s (28538%num)) e41271 e41268.
 pose e41269 := branch (active s (28500%num)) e41270 e41268.
 pose e41260 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41269 e41268.
 pose e41265 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op2 s))) e41260.
 pose e41264 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op2 s))) e41265.
 pose e41263 := branch (active s (26375%num)) e41264 e41260.
 pose e41262 := branch (active s (26368%num)) e41263 e41260.
 pose e41261 := branch (active s (26329%num)) e41262 e41260.
 pose e41253 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41261 e41260.
 pose e41257 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op3 s))) e41253.
 pose e41256 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op3 s))) e41257.
 pose e41255 := branch (active s (24168%num)) e41256 e41253.
 pose e41254 := branch (active s (24129%num)) e41255 e41253.
 pose e41245 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41254 e41253.
 pose e41250 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op4 s))) e41245.
 pose e41249 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op4 s))) e41250.
 pose e41248 := branch (active s (22008%num)) e41249 e41245.
 pose e41247 := branch (active s (22003%num)) e41248 e41245.
 pose e41246 := branch (active s (21965%num)) e41247 e41245.
 pose e41237 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41246 e41245.
 pose e41242 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op5 s))) e41237.
 pose e41241 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op5 s))) e41242.
 pose e41240 := branch (active s (19676%num)) e41241 e41237.
 pose e41239 := branch (active s (19670%num)) e41240 e41237.
 pose e41238 := branch (active s (19631%num)) e41239 e41237.
 pose e41236 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41238 e41237.
 have He41268:e41268 = (if O.same O.RW f then if W.permit O.RW s then (sip_slot s (O.drive O.RW s) None) else None else None) := step_RW s f (sip_slot s (O.drive O.RW s) None) None Code.
 have He41260:e41260 = (if O.same O.RS f then if W.permit O.RS s then (sip_slot s (O.drive O.RS s) e41268) else e41268 else e41268) := step_RS s f (sip_slot s (O.drive O.RS s) e41268) e41268 Code.
 have He41253:e41253 = (if O.same O.RC f then if W.permit O.RC s then (sip_slot s (O.drive O.RC s) e41260) else e41260 else e41260) := step_RC s f (sip_slot s (O.drive O.RC s) e41260) e41260 Code.
 have He41245:e41245 = (if O.same O.RWI f then if W.permit O.RWI s then (sip_slot s (O.drive O.RWI s) e41253) else e41253 else e41253) := step_RWI s f (sip_slot s (O.drive O.RWI s) e41253) e41253 Code.
 have He41237:e41237 = (if O.same O.RSI f then if W.permit O.RSI s then (sip_slot s (O.drive O.RSI s) e41245) else e41245 else e41245) := step_RSI s f (sip_slot s (O.drive O.RSI s) e41245) e41245 Code.
 have He41236:e41236 = (if O.same O.RCI f then if W.permit O.RCI s then (sip_slot s (O.drive O.RCI s) e41237) else e41237 else e41237) := step_RCI s f (sip_slot s (O.drive O.RCI s) e41237) e41237 Code.
 change (branch (active s 11610%num) e41236 None = if W.permit f s then sip_slot s (O.drive f s) None else None).
 rewrite Live He41236 He41237 He41245 He41253 He41260 He41268. destruct f;reflexivity.
Qed.
Lemma sip_dut x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 Store.acc 78923%num x=Store.acc 79019%num x ->
 sip_issue x = if writing x then sip_slot y (ex_request x) None else None.
Proof.
 move=> Width Len Same IP.
 unfold sip_issue. rewrite IP.
 change ((if active x 76042%num then None else (if strobe x 9 324 then Some (Access Supervisor (ex_request x)) else (if strobe x 10 836 then Some (Access MachinePending (ex_request x)) else (None)))) = if writing x then sip_slot y (ex_request x) None else None).
 rewrite /writing (select x y 9 324 ltac:(vm_compute; repeat split; reflexivity) Width Len Same) (select x y 10 836 ltac:(vm_compute; repeat split; reflexivity) Width Len Same). by case:(active x 76042%num);case:(active x 79019%num).
Qed.
Print Assumptions sip_ref.
Print Assumptions sip_dut.
End CSRPortIRQRoute.
