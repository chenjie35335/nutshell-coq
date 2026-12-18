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
From NutFixed Require Import CSRPortIRQIntent CSRPortInvalidForms CSRPortOpcode.
Module CSRPortDeniedIRQ.
Import CSRPortIRQIntent.CSRPortIRQInstructions.
Import CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortIRQMasks CSRPortWindow.CSRPortWindow CSRPortIRQPorts CSRPortIRQPolicy.
Module Invalid:=CSRPortInvalidForms.CSRPortInvalidForms.
Module Op:=CSRPortOpcode.CSRPortOpcode.
Definition satp_rest (s:Store.t) (base:option command) : option command :=
 let e30906 := branch (active s (11610%num)) base None in
 e30906.
Theorem satp s : Invalid.disabled s -> satp_reference s = None.
Proof.
 move=> D.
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
 have He30931: e30931 = None := Invalid.skip s D Op.RW e30938 None.
 have He30925: e30925 = e30931 := Invalid.skip s D Op.RS e30933 e30931.
 have He30920: e30920 = e30925 := Invalid.skip s D Op.RC e30927 e30925.
 have He30914: e30914 = e30920 := Invalid.skip s D Op.RWI e30922 e30920.
 have He30908: e30908 = e30914 := Invalid.skip s D Op.RSI e30916 e30914.
 have He30907: e30907 = e30908 := Invalid.skip s D Op.RCI e30910 e30908.
 change (satp_rest s e30907 = None).
 rewrite He30907 He30908 He30914 He30920 He30925 He30931.
 unfold satp_rest, branch. by case:(active s (11610%num)).
Qed.
Print Assumptions satp.
Definition misa_rest (s:Store.t) (base:option command) : option command :=
 let e41652 := branch (active s (11610%num)) base None in
 e41652.
Theorem misa s : Invalid.disabled s -> misa_reference s = None.
Proof.
 move=> D.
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
 have He41677: e41677 = None := Invalid.skip s D Op.RW e41684 None.
 have He41671: e41671 = e41677 := Invalid.skip s D Op.RS e41679 e41677.
 have He41666: e41666 = e41671 := Invalid.skip s D Op.RC e41673 e41671.
 have He41660: e41660 = e41666 := Invalid.skip s D Op.RWI e41668 e41666.
 have He41654: e41654 = e41660 := Invalid.skip s D Op.RSI e41662 e41660.
 have He41653: e41653 = e41654 := Invalid.skip s D Op.RCI e41656 e41654.
 change (misa_rest s e41653 = None).
 rewrite He41653 He41654 He41660 He41666 He41671 He41677.
 unfold misa_rest, branch. by case:(active s (11610%num)).
Qed.
Print Assumptions misa.
Definition sie_rest (s:Store.t) (base:option command) : option command :=
 let e41550 := branch (active s (11610%num)) base None in
 e41550.
Theorem sie s : Invalid.disabled s -> sie_reference s = None.
Proof.
 move=> D.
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
 have He41583: e41583 = None := Invalid.skip s D Op.RW e41592 None.
 have He41575: e41575 = e41583 := Invalid.skip s D Op.RS e41585 e41583.
 have He41568: e41568 = e41575 := Invalid.skip s D Op.RC e41577 e41575.
 have He41560: e41560 = e41568 := Invalid.skip s D Op.RWI e41570 e41568.
 have He41552: e41552 = e41560 := Invalid.skip s D Op.RSI e41562 e41560.
 have He41551: e41551 = e41552 := Invalid.skip s D Op.RCI e41554 e41552.
 change (sie_rest s e41551 = None).
 rewrite He41551 He41552 He41560 He41568 He41575 He41583.
 unfold sie_rest, branch. by case:(active s (11610%num)).
Qed.
Print Assumptions sie.
Definition sip_rest (s:Store.t) (base:option command) : option command :=
 let e41235 := branch (active s (11610%num)) base None in
 e41235.
Theorem sip s : Invalid.disabled s -> sip_reference s = None.
Proof.
 move=> D.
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
 have He41268: e41268 = None := Invalid.skip s D Op.RW e41277 None.
 have He41260: e41260 = e41268 := Invalid.skip s D Op.RS e41270 e41268.
 have He41253: e41253 = e41260 := Invalid.skip s D Op.RC e41262 e41260.
 have He41245: e41245 = e41253 := Invalid.skip s D Op.RWI e41255 e41253.
 have He41237: e41237 = e41245 := Invalid.skip s D Op.RSI e41247 e41245.
 have He41236: e41236 = e41237 := Invalid.skip s D Op.RCI e41239 e41237.
 change (sip_rest s e41236 = None).
 rewrite He41236 He41237 He41245 He41253 He41260 He41268.
 unfold sip_rest, branch. by case:(active s (11610%num)).
Qed.
Print Assumptions sip.
End CSRPortDeniedIRQ.
