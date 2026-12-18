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
From NutFixed Require Import CSRPortGuardIntent CSRPortGuardPolicy CSRPortIRQRoute CSRPortWritePolicy CSRPortOpcode.
Module CSRPortGuardRoute.
Import CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortGuardIntent.Instructions CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.
Import CSRPortGuardPolicy.CSRPortGuardPolicy.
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
Lemma mepc_ref s f : active s 11610%num=true -> active s 19315%num=false ->
 opcode (Store.acc 19145%num s)=O.literal32 f ->
 mepc_reference s = if W.permit f s then slot s 833 (O.drive f s) None else None.
Proof.
 move=> Live Clear Code.
 pose e45177 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op0 s))) None.
 pose e45176 := branch (active s (30706%num)) e45177 None.
 pose e45175 := branch (active s (30666%num)) e45176 None.
 pose e45169 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e45175 None.
 pose e45173 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op1 s))) e45169.
 pose e45172 := branch (active s (28545%num)) e45173 e45169.
 pose e45171 := branch (active s (28538%num)) e45172 e45169.
 pose e45170 := branch (active s (28500%num)) e45171 e45169.
 pose e45163 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e45170 e45169.
 pose e45167 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op2 s))) e45163.
 pose e45166 := branch (active s (26375%num)) e45167 e45163.
 pose e45165 := branch (active s (26368%num)) e45166 e45163.
 pose e45164 := branch (active s (26329%num)) e45165 e45163.
 pose e45158 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e45164 e45163.
 pose e45161 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op3 s))) e45158.
 pose e45160 := branch (active s (24168%num)) e45161 e45158.
 pose e45159 := branch (active s (24129%num)) e45160 e45158.
 pose e45152 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e45159 e45158.
 pose e45156 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op4 s))) e45152.
 pose e45155 := branch (active s (22008%num)) e45156 e45152.
 pose e45154 := branch (active s (22003%num)) e45155 e45152.
 pose e45153 := branch (active s (21965%num)) e45154 e45152.
 pose e45146 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e45153 e45152.
 pose e45150 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op5 s))) e45146.
 pose e45149 := branch (active s (19676%num)) e45150 e45146.
 pose e45148 := branch (active s (19670%num)) e45149 e45146.
 pose e45147 := branch (active s (19631%num)) e45148 e45146.
 pose e45136 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e45147 e45146.
 pose e45139 := branch (active s (19334%num)) (Some (Trap (Store.acc (19147%num) s))) e45136.
 pose e45138 := branch (active s (19328%num)) (Some (Trap (Store.acc (19147%num) s))) e45139.
 pose e45137 := branch (active s (19320%num)) e45136 e45138.
 pose e45135 := branch (active s (19315%num)) e45137 e45136.
 have He45169:e45169 = (if O.same O.RW f then if W.permit O.RW s then (slot s 833 (O.drive O.RW s) None) else None else None) := step_RW s f (slot s 833 (O.drive O.RW s) None) None Code.
 have He45163:e45163 = (if O.same O.RS f then if W.permit O.RS s then (slot s 833 (O.drive O.RS s) e45169) else e45169 else e45169) := step_RS s f (slot s 833 (O.drive O.RS s) e45169) e45169 Code.
 have He45158:e45158 = (if O.same O.RC f then if W.permit O.RC s then (slot s 833 (O.drive O.RC s) e45163) else e45163 else e45163) := step_RC s f (slot s 833 (O.drive O.RC s) e45163) e45163 Code.
 have He45152:e45152 = (if O.same O.RWI f then if W.permit O.RWI s then (slot s 833 (O.drive O.RWI s) e45158) else e45158 else e45158) := step_RWI s f (slot s 833 (O.drive O.RWI s) e45158) e45158 Code.
 have He45146:e45146 = (if O.same O.RSI f then if W.permit O.RSI s then (slot s 833 (O.drive O.RSI s) e45152) else e45152 else e45152) := step_RSI s f (slot s 833 (O.drive O.RSI s) e45152) e45152 Code.
 have He45136:e45136 = (if O.same O.RCI f then if W.permit O.RCI s then (slot s 833 (O.drive O.RCI s) e45146) else e45146 else e45146) := step_RCI s f (slot s 833 (O.drive O.RCI s) e45146) e45146 Code.
 change (branch (active s 11610%num) (branch (active s (19315%num)) e45137 e45136) None = if W.permit f s then slot s 833 (O.drive f s) None else None).
 rewrite Live ?Clear He45136 He45146 He45152 He45158 He45163 He45169. destruct f;reflexivity.
Qed.
Lemma mepc_dut x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 active x 77895%num=false ->
 mepc_issue x = if Rte.writing x then slot y 833 (ex_request x) None else None.
Proof.
 move=> Width Len Same Clear.
 unfold mepc_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset, choose. rewrite ?Clear.
 change ((if active x 76042%num then None else (if Rte.strobe x 10 833 then Some (Software (ex_request x)) else None)) = if Rte.writing x then slot y 833 (ex_request x) None else None).
 rewrite /Rte.writing (Rte.select x y 10 833 ltac:(vm_compute;repeat split;reflexivity) Width Len Same).
 by case:(active x 76042%num);case:(active x 79019%num).
Qed.
Print Assumptions mepc_ref.
Print Assumptions mepc_dut.
Lemma mtvec_ref s f : active s 11610%num=true -> active s 19315%num=false ->
 opcode (Store.acc 19145%num s)=O.literal32 f ->
 mtvec_reference s = if W.permit f s then slot s 773 (O.drive f s) None else None.
Proof.
 move=> Live Clear Code.
 pose e41525 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op0 s))) None.
 pose e41524 := branch (active s (30706%num)) e41525 None.
 pose e41523 := branch (active s (30666%num)) e41524 None.
 pose e41517 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41523 None.
 pose e41521 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op1 s))) e41517.
 pose e41520 := branch (active s (28545%num)) e41521 e41517.
 pose e41519 := branch (active s (28538%num)) e41520 e41517.
 pose e41518 := branch (active s (28500%num)) e41519 e41517.
 pose e41511 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41518 e41517.
 pose e41515 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op2 s))) e41511.
 pose e41514 := branch (active s (26375%num)) e41515 e41511.
 pose e41513 := branch (active s (26368%num)) e41514 e41511.
 pose e41512 := branch (active s (26329%num)) e41513 e41511.
 pose e41506 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41512 e41511.
 pose e41509 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op3 s))) e41506.
 pose e41508 := branch (active s (24168%num)) e41509 e41506.
 pose e41507 := branch (active s (24129%num)) e41508 e41506.
 pose e41500 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41507 e41506.
 pose e41504 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op4 s))) e41500.
 pose e41503 := branch (active s (22008%num)) e41504 e41500.
 pose e41502 := branch (active s (22003%num)) e41503 e41500.
 pose e41501 := branch (active s (21965%num)) e41502 e41500.
 pose e41494 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41501 e41500.
 pose e41498 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op5 s))) e41494.
 pose e41497 := branch (active s (19676%num)) e41498 e41494.
 pose e41496 := branch (active s (19670%num)) e41497 e41494.
 pose e41495 := branch (active s (19631%num)) e41496 e41494.
 pose e41493 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41495 e41494.
 have He41517:e41517 = (if O.same O.RW f then if W.permit O.RW s then (slot s 773 (O.drive O.RW s) None) else None else None) := step_RW s f (slot s 773 (O.drive O.RW s) None) None Code.
 have He41511:e41511 = (if O.same O.RS f then if W.permit O.RS s then (slot s 773 (O.drive O.RS s) e41517) else e41517 else e41517) := step_RS s f (slot s 773 (O.drive O.RS s) e41517) e41517 Code.
 have He41506:e41506 = (if O.same O.RC f then if W.permit O.RC s then (slot s 773 (O.drive O.RC s) e41511) else e41511 else e41511) := step_RC s f (slot s 773 (O.drive O.RC s) e41511) e41511 Code.
 have He41500:e41500 = (if O.same O.RWI f then if W.permit O.RWI s then (slot s 773 (O.drive O.RWI s) e41506) else e41506 else e41506) := step_RWI s f (slot s 773 (O.drive O.RWI s) e41506) e41506 Code.
 have He41494:e41494 = (if O.same O.RSI f then if W.permit O.RSI s then (slot s 773 (O.drive O.RSI s) e41500) else e41500 else e41500) := step_RSI s f (slot s 773 (O.drive O.RSI s) e41500) e41500 Code.
 have He41493:e41493 = (if O.same O.RCI f then if W.permit O.RCI s then (slot s 773 (O.drive O.RCI s) e41494) else e41494 else e41494) := step_RCI s f (slot s 773 (O.drive O.RCI s) e41494) e41494 Code.
 change (branch (active s 11610%num) (e41493) None = if W.permit f s then slot s 773 (O.drive f s) None else None).
 rewrite Live ?Clear He41493 He41494 He41500 He41506 He41511 He41517. destruct f;reflexivity.
Qed.
Lemma mtvec_dut x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 active x 77895%num=false ->
 mtvec_issue x = if Rte.writing x then slot y 773 (ex_request x) None else None.
Proof.
 move=> Width Len Same Clear.
 unfold mtvec_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. rewrite ?Clear.
 change ((if active x 76042%num then None else (if Rte.strobe x 10 773 then Some (Software (ex_request x)) else None)) = if Rte.writing x then slot y 773 (ex_request x) None else None).
 rewrite /Rte.writing (Rte.select x y 10 773 ltac:(vm_compute;repeat split;reflexivity) Width Len Same).
 by case:(active x 76042%num);case:(active x 79019%num).
Qed.
Print Assumptions mtvec_ref.
Print Assumptions mtvec_dut.
Lemma mideleg_ref s f : active s 11610%num=true -> active s 19315%num=false ->
 opcode (Store.acc 19145%num s)=O.literal32 f ->
 mideleg_reference s = if W.permit f s then slot s 771 (O.drive f s) None else None.
Proof.
 move=> Live Clear Code.
 pose e30746 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op0 s))) None.
 pose e30745 := branch (active s (30706%num)) e30746 None.
 pose e30744 := branch (active s (30666%num)) e30745 None.
 pose e30738 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e30744 None.
 pose e30742 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op1 s))) e30738.
 pose e30741 := branch (active s (28545%num)) e30742 e30738.
 pose e30740 := branch (active s (28538%num)) e30741 e30738.
 pose e30739 := branch (active s (28500%num)) e30740 e30738.
 pose e30732 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e30739 e30738.
 pose e30736 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op2 s))) e30732.
 pose e30735 := branch (active s (26375%num)) e30736 e30732.
 pose e30734 := branch (active s (26368%num)) e30735 e30732.
 pose e30733 := branch (active s (26329%num)) e30734 e30732.
 pose e30727 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e30733 e30732.
 pose e30730 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op3 s))) e30727.
 pose e30729 := branch (active s (24168%num)) e30730 e30727.
 pose e30728 := branch (active s (24129%num)) e30729 e30727.
 pose e30721 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e30728 e30727.
 pose e30725 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op4 s))) e30721.
 pose e30724 := branch (active s (22008%num)) e30725 e30721.
 pose e30723 := branch (active s (22003%num)) e30724 e30721.
 pose e30722 := branch (active s (21965%num)) e30723 e30721.
 pose e30715 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e30722 e30721.
 pose e30719 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op5 s))) e30715.
 pose e30718 := branch (active s (19676%num)) e30719 e30715.
 pose e30717 := branch (active s (19670%num)) e30718 e30715.
 pose e30716 := branch (active s (19631%num)) e30717 e30715.
 pose e30714 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e30716 e30715.
 have He30738:e30738 = (if O.same O.RW f then if W.permit O.RW s then (slot s 771 (O.drive O.RW s) None) else None else None) := step_RW s f (slot s 771 (O.drive O.RW s) None) None Code.
 have He30732:e30732 = (if O.same O.RS f then if W.permit O.RS s then (slot s 771 (O.drive O.RS s) e30738) else e30738 else e30738) := step_RS s f (slot s 771 (O.drive O.RS s) e30738) e30738 Code.
 have He30727:e30727 = (if O.same O.RC f then if W.permit O.RC s then (slot s 771 (O.drive O.RC s) e30732) else e30732 else e30732) := step_RC s f (slot s 771 (O.drive O.RC s) e30732) e30732 Code.
 have He30721:e30721 = (if O.same O.RWI f then if W.permit O.RWI s then (slot s 771 (O.drive O.RWI s) e30727) else e30727 else e30727) := step_RWI s f (slot s 771 (O.drive O.RWI s) e30727) e30727 Code.
 have He30715:e30715 = (if O.same O.RSI f then if W.permit O.RSI s then (slot s 771 (O.drive O.RSI s) e30721) else e30721 else e30721) := step_RSI s f (slot s 771 (O.drive O.RSI s) e30721) e30721 Code.
 have He30714:e30714 = (if O.same O.RCI f then if W.permit O.RCI s then (slot s 771 (O.drive O.RCI s) e30715) else e30715 else e30715) := step_RCI s f (slot s 771 (O.drive O.RCI s) e30715) e30715 Code.
 change (branch (active s 11610%num) (e30714) None = if W.permit f s then slot s 771 (O.drive f s) None else None).
 rewrite Live ?Clear He30714 He30715 He30721 He30727 He30732 He30738. destruct f;reflexivity.
Qed.
Lemma mideleg_dut x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 active x 77895%num=false ->
 mideleg_issue x = if Rte.writing x then slot y 771 (ex_request x) None else None.
Proof.
 move=> Width Len Same Clear.
 unfold mideleg_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. rewrite ?Clear.
 change ((if active x 76042%num then None else (if Rte.strobe x 10 771 then Some (Software (ex_request x)) else None)) = if Rte.writing x then slot y 771 (ex_request x) None else None).
 rewrite /Rte.writing (Rte.select x y 10 771 ltac:(vm_compute;repeat split;reflexivity) Width Len Same).
 by case:(active x 76042%num);case:(active x 79019%num).
Qed.
Print Assumptions mideleg_ref.
Print Assumptions mideleg_dut.
Lemma medeleg_ref s f : active s 11610%num=true -> active s 19315%num=false ->
 opcode (Store.acc 19145%num s)=O.literal32 f ->
 medeleg_reference s = if W.permit f s then slot s 770 (O.drive f s) None else None.
Proof.
 move=> Live Clear Code.
 pose e30810 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op0 s))) None.
 pose e30809 := branch (active s (30706%num)) e30810 None.
 pose e30808 := branch (active s (30666%num)) e30809 None.
 pose e30802 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e30808 None.
 pose e30806 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op1 s))) e30802.
 pose e30805 := branch (active s (28545%num)) e30806 e30802.
 pose e30804 := branch (active s (28538%num)) e30805 e30802.
 pose e30803 := branch (active s (28500%num)) e30804 e30802.
 pose e30796 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e30803 e30802.
 pose e30800 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op2 s))) e30796.
 pose e30799 := branch (active s (26375%num)) e30800 e30796.
 pose e30798 := branch (active s (26368%num)) e30799 e30796.
 pose e30797 := branch (active s (26329%num)) e30798 e30796.
 pose e30791 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e30797 e30796.
 pose e30794 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op3 s))) e30791.
 pose e30793 := branch (active s (24168%num)) e30794 e30791.
 pose e30792 := branch (active s (24129%num)) e30793 e30791.
 pose e30785 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e30792 e30791.
 pose e30789 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op4 s))) e30785.
 pose e30788 := branch (active s (22008%num)) e30789 e30785.
 pose e30787 := branch (active s (22003%num)) e30788 e30785.
 pose e30786 := branch (active s (21965%num)) e30787 e30785.
 pose e30779 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e30786 e30785.
 pose e30783 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op5 s))) e30779.
 pose e30782 := branch (active s (19676%num)) e30783 e30779.
 pose e30781 := branch (active s (19670%num)) e30782 e30779.
 pose e30780 := branch (active s (19631%num)) e30781 e30779.
 pose e30778 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e30780 e30779.
 have He30802:e30802 = (if O.same O.RW f then if W.permit O.RW s then (slot s 770 (O.drive O.RW s) None) else None else None) := step_RW s f (slot s 770 (O.drive O.RW s) None) None Code.
 have He30796:e30796 = (if O.same O.RS f then if W.permit O.RS s then (slot s 770 (O.drive O.RS s) e30802) else e30802 else e30802) := step_RS s f (slot s 770 (O.drive O.RS s) e30802) e30802 Code.
 have He30791:e30791 = (if O.same O.RC f then if W.permit O.RC s then (slot s 770 (O.drive O.RC s) e30796) else e30796 else e30796) := step_RC s f (slot s 770 (O.drive O.RC s) e30796) e30796 Code.
 have He30785:e30785 = (if O.same O.RWI f then if W.permit O.RWI s then (slot s 770 (O.drive O.RWI s) e30791) else e30791 else e30791) := step_RWI s f (slot s 770 (O.drive O.RWI s) e30791) e30791 Code.
 have He30779:e30779 = (if O.same O.RSI f then if W.permit O.RSI s then (slot s 770 (O.drive O.RSI s) e30785) else e30785 else e30785) := step_RSI s f (slot s 770 (O.drive O.RSI s) e30785) e30785 Code.
 have He30778:e30778 = (if O.same O.RCI f then if W.permit O.RCI s then (slot s 770 (O.drive O.RCI s) e30779) else e30779 else e30779) := step_RCI s f (slot s 770 (O.drive O.RCI s) e30779) e30779 Code.
 change (branch (active s 11610%num) (e30778) None = if W.permit f s then slot s 770 (O.drive f s) None else None).
 rewrite Live ?Clear He30778 He30779 He30785 He30791 He30796 He30802. destruct f;reflexivity.
Qed.
Lemma medeleg_dut x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 active x 77895%num=false ->
 medeleg_issue x = if Rte.writing x then slot y 770 (ex_request x) None else None.
Proof.
 move=> Width Len Same Clear.
 unfold medeleg_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. rewrite ?Clear.
 change ((if active x 76042%num then None else (if Rte.strobe x 10 770 then Some (Software (ex_request x)) else None)) = if Rte.writing x then slot y 770 (ex_request x) None else None).
 rewrite /Rte.writing (Rte.select x y 10 770 ltac:(vm_compute;repeat split;reflexivity) Width Len Same).
 by case:(active x 76042%num);case:(active x 79019%num).
Qed.
Print Assumptions medeleg_ref.
Print Assumptions medeleg_dut.
End CSRPortGuardRoute.
