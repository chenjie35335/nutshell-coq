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
From NutFixed Require Import CSRPortGuardEdges CSRPortGuardSources CSRPortReserved.
From NutFixed Require Import CSRPortGuardPolicy.
From NutFixed Require Import CSRPortGuardIntent CSRPortInvalidForms CSRPortOpcode.
Module CSRPortDeniedGuard.
Import CSRPortGuardIntent.Instructions.
Import CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortGuardMasks CSRPortReserved.CSRPortReserved CSRPortArithmetic.CSRPortArithmetic CSRPortTrapLogic.CSRPortTrapLogic GroupWrites.
Import CSRPortGuardPolicy.CSRPortGuardPolicy.
Module Invalid:=CSRPortInvalidForms.CSRPortInvalidForms.
Module Op:=CSRPortOpcode.CSRPortOpcode.
Definition mepc_rest (s:Store.t) (base:option command) : option command :=
 let e45139 := branch (active s (19334%num)) (Some (Trap (Store.acc (19147%num) s))) base in
 let e45138 := branch (active s (19328%num)) (Some (Trap (Store.acc (19147%num) s))) e45139 in
 let e45137 := branch (active s (19320%num)) base e45138 in
 let e45135 := branch (active s (19315%num)) e45137 base in
 let e45134 := branch (active s (11610%num)) e45135 None in
 e45134.
Theorem mepc s : Invalid.disabled s -> mepc_reference s = mepc_rest s None.
Proof.
 move=> D.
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
 have He45169: e45169 = None := Invalid.skip s D Op.RW e45176 None.
 have He45163: e45163 = e45169 := Invalid.skip s D Op.RS e45171 e45169.
 have He45158: e45158 = e45163 := Invalid.skip s D Op.RC e45165 e45163.
 have He45152: e45152 = e45158 := Invalid.skip s D Op.RWI e45160 e45158.
 have He45146: e45146 = e45152 := Invalid.skip s D Op.RSI e45154 e45152.
 have He45136: e45136 = e45146 := Invalid.skip s D Op.RCI e45148 e45146.
 change (mepc_rest s e45136 = mepc_rest s None).
 rewrite He45136 He45146 He45152 He45158 He45163 He45169.
 reflexivity.
Qed.
Print Assumptions mepc.
Definition mtvec_rest (s:Store.t) (base:option command) : option command :=
 let e41492 := branch (active s (11610%num)) base None in
 e41492.
Theorem mtvec s : Invalid.disabled s -> mtvec_reference s = None.
Proof.
 move=> D.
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
 have He41517: e41517 = None := Invalid.skip s D Op.RW e41524 None.
 have He41511: e41511 = e41517 := Invalid.skip s D Op.RS e41519 e41517.
 have He41506: e41506 = e41511 := Invalid.skip s D Op.RC e41513 e41511.
 have He41500: e41500 = e41506 := Invalid.skip s D Op.RWI e41508 e41506.
 have He41494: e41494 = e41500 := Invalid.skip s D Op.RSI e41502 e41500.
 have He41493: e41493 = e41494 := Invalid.skip s D Op.RCI e41496 e41494.
 change (mtvec_rest s e41493 = None).
 rewrite He41493 He41494 He41500 He41506 He41511 He41517.
 unfold mtvec_rest, branch. by case:(active s (11610%num)).
Qed.
Print Assumptions mtvec.
Definition mideleg_rest (s:Store.t) (base:option command) : option command :=
 let e30713 := branch (active s (11610%num)) base None in
 e30713.
Theorem mideleg s : Invalid.disabled s -> mideleg_reference s = None.
Proof.
 move=> D.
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
 have He30738: e30738 = None := Invalid.skip s D Op.RW e30745 None.
 have He30732: e30732 = e30738 := Invalid.skip s D Op.RS e30740 e30738.
 have He30727: e30727 = e30732 := Invalid.skip s D Op.RC e30734 e30732.
 have He30721: e30721 = e30727 := Invalid.skip s D Op.RWI e30729 e30727.
 have He30715: e30715 = e30721 := Invalid.skip s D Op.RSI e30723 e30721.
 have He30714: e30714 = e30715 := Invalid.skip s D Op.RCI e30717 e30715.
 change (mideleg_rest s e30714 = None).
 rewrite He30714 He30715 He30721 He30727 He30732 He30738.
 unfold mideleg_rest, branch. by case:(active s (11610%num)).
Qed.
Print Assumptions mideleg.
Definition medeleg_rest (s:Store.t) (base:option command) : option command :=
 let e30777 := branch (active s (11610%num)) base None in
 e30777.
Theorem medeleg s : Invalid.disabled s -> medeleg_reference s = None.
Proof.
 move=> D.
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
 have He30802: e30802 = None := Invalid.skip s D Op.RW e30809 None.
 have He30796: e30796 = e30802 := Invalid.skip s D Op.RS e30804 e30802.
 have He30791: e30791 = e30796 := Invalid.skip s D Op.RC e30798 e30796.
 have He30785: e30785 = e30791 := Invalid.skip s D Op.RWI e30793 e30791.
 have He30779: e30779 = e30785 := Invalid.skip s D Op.RSI e30787 e30785.
 have He30778: e30778 = e30779 := Invalid.skip s D Op.RCI e30781 e30779.
 change (medeleg_rest s e30778 = None).
 rewrite He30778 He30779 He30785 He30791 He30796 He30802.
 unfold medeleg_rest, branch. by case:(active s (11610%num)).
Qed.
Print Assumptions medeleg.
End CSRPortDeniedGuard.
