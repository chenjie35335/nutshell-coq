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
From NutFixed Require Import CSRPortStatusCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortTrapMux.
From NutFixed Require Import PCRegisterCapture CSRPortReserved CSRPortStatusFields CSRPortStatusSources.
Import CSRPortArithmetic.CSRPortArithmetic CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortReserved.CSRPortReserved CSRPortStatusFields.CSRPortStatusFields CSRPortStatusSourceCones.
From NutFixed Require Import CSRPortStatusPorts CSRPortStatusPacked CSRPortStatusMasks CSRPortStatusPolicy.
From NutFixed Require Import CSRPortStatusIntent CSRPortDeniedStatus CSRPortIRQRoute CSRPortWritePolicy CSRPortOpcode.
Module CSRPortStatusRoute.
Import CSRPortALU.CSRPortALU CSRPortStatusIntent.CSRPortStatusInstructions
 CSRPortWindow.CSRPortWindow CSRPortStatusPolicy.CSRPortStatusPolicy CSRPortDeniedStatus.CSRPortDeniedStatus.
Module W:=CSRPortWritePolicy.CSRPortWritePolicy.
Module O:=CSRPortOpcode.CSRPortOpcode.
Definition slot s r (base:option command) :=
 if W.hit s 256 then Some (Supervisor r) else
 if W.hit s 768 then Some (Machine r) else base.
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
Lemma status_ref s f : opcode (Store.acc 19145%num s)=O.literal32 f ->
 status_reference s = status_rest s (if W.permit f s then slot s (O.drive f s) (returns s) else returns s).
Proof.
 move=> Code.
 pose e45348 := branch (active s (45354%num)) None (Some (ReturnS (active s (45354%num)))).
 pose e45120 := branch (active s (45344%num)) e45348 None.
 pose e45121 := branch (active s (45128%num)) (Some ReturnM) e45120.
 pose e41752 := branch (active s (45115%num)) e45121 e45120.
 pose e41756 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op0 s))) e41752.
 pose e41755 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op0 s))) e41756.
 pose e41754 := branch (active s (30706%num)) e41755 e41752.
 pose e41753 := branch (active s (30666%num)) e41754 e41752.
 pose e41744 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41753 e41752.
 pose e41749 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op1 s))) e41744.
 pose e41748 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op1 s))) e41749.
 pose e41747 := branch (active s (28545%num)) e41748 e41744.
 pose e41746 := branch (active s (28538%num)) e41747 e41744.
 pose e41745 := branch (active s (28500%num)) e41746 e41744.
 pose e41736 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41745 e41744.
 pose e41741 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op2 s))) e41736.
 pose e41740 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op2 s))) e41741.
 pose e41739 := branch (active s (26375%num)) e41740 e41736.
 pose e41738 := branch (active s (26368%num)) e41739 e41736.
 pose e41737 := branch (active s (26329%num)) e41738 e41736.
 pose e41729 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41737 e41736.
 pose e41733 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op3 s))) e41729.
 pose e41732 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op3 s))) e41733.
 pose e41731 := branch (active s (24168%num)) e41732 e41729.
 pose e41730 := branch (active s (24129%num)) e41731 e41729.
 pose e41721 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41730 e41729.
 pose e41726 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op4 s))) e41721.
 pose e41725 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op4 s))) e41726.
 pose e41724 := branch (active s (22008%num)) e41725 e41721.
 pose e41723 := branch (active s (22003%num)) e41724 e41721.
 pose e41722 := branch (active s (21965%num)) e41723 e41721.
 pose e41713 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41722 e41721.
 pose e41718 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op5 s))) e41713.
 pose e41717 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op5 s))) e41718.
 pose e41716 := branch (active s (19676%num)) e41717 e41713.
 pose e41715 := branch (active s (19670%num)) e41716 e41713.
 pose e41714 := branch (active s (19631%num)) e41715 e41713.
 pose e19335 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41714 e41713.
 have He41744:e41744 = (if O.same O.RW f then if W.permit O.RW s then (slot s (O.drive O.RW s) e41752) else e41752 else e41752) := step_RW s f (slot s (O.drive O.RW s) e41752) e41752 Code.
 have He41736:e41736 = (if O.same O.RS f then if W.permit O.RS s then (slot s (O.drive O.RS s) e41744) else e41744 else e41744) := step_RS s f (slot s (O.drive O.RS s) e41744) e41744 Code.
 have He41729:e41729 = (if O.same O.RC f then if W.permit O.RC s then (slot s (O.drive O.RC s) e41736) else e41736 else e41736) := step_RC s f (slot s (O.drive O.RC s) e41736) e41736 Code.
 have He41721:e41721 = (if O.same O.RWI f then if W.permit O.RWI s then (slot s (O.drive O.RWI s) e41729) else e41729 else e41729) := step_RWI s f (slot s (O.drive O.RWI s) e41729) e41729 Code.
 have He41713:e41713 = (if O.same O.RSI f then if W.permit O.RSI s then (slot s (O.drive O.RSI s) e41721) else e41721 else e41721) := step_RSI s f (slot s (O.drive O.RSI s) e41721) e41721 Code.
 have He19335:e19335 = (if O.same O.RCI f then if W.permit O.RCI s then (slot s (O.drive O.RCI s) e41713) else e41713 else e41713) := step_RCI s f (slot s (O.drive O.RCI s) e41713) e41713 Code.
 change (status_rest s e19335 = status_rest s (if W.permit f s then slot s (O.drive f s) e41752 else e41752)).
 rewrite He19335 He41713 He41721 He41729 He41736 He41744. destruct f;reflexivity.
Qed.
Definition arbitration x (base:option command) :=
 if reset x then None else
 choose x 77895%num (Some (Exception (active x 77999%num) (Store.acc 76658%num x)))
 (choose x 78033%num (Some ReturnU)
 (choose x 78131%num (Some (ReturnS false))
 (choose x 78233%num (Some ReturnM) base))).
Lemma status_dut x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 status_issue x = arbitration x (if active x 79019%num then slot y (ex_request x) None else None).
Proof.
 move=> Width Len Same.
 change (arbitration x
  (if CSRPortIRQRoute.CSRPortIRQRoute.strobe x 10 768 then Some (Machine (ex_request x)) else
   if CSRPortIRQRoute.CSRPortIRQRoute.strobe x 9 256 then Some (Supervisor (ex_request x)) else None) =
  arbitration x (if active x 79019%num then slot y (ex_request x) None else None)).
 rewrite (CSRPortIRQRoute.CSRPortIRQRoute.select x y 10 768 ltac:(vm_compute;repeat split;reflexivity) Width Len Same)
         (CSRPortIRQRoute.CSRPortIRQRoute.select x y 9 256 ltac:(vm_compute;repeat split;reflexivity) Width Len Same).
 case:(active x 79019%num);last reflexivity.
 unfold slot. case S:(W.hit y 256);case M:(W.hit y 768);try reflexivity.
 have E:=Logic.eq_trans (Logic.eq_sym (CSRPortIRQRoute.CSRPortIRQRoute.selected_address y 256 Len S))
          (CSRPortIRQRoute.CSRPortIRQRoute.selected_address y 768 Len M).
 discriminate E.
Qed.
Print Assumptions status_ref.
Print Assumptions status_dut.
End CSRPortStatusRoute.
