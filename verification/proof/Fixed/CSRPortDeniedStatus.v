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
From NutFixed Require Import CSRPortStatusIntent CSRPortInvalidForms CSRPortOpcode.
Module CSRPortDeniedStatus.
Import CSRPortStatusIntent.CSRPortStatusInstructions.
Import CSRPortALU.CSRPortALU CSRPortStatusMasks.CSRPortStatusMasks CSRPortWindow.CSRPortWindow CSRPortStatusPorts.CSRPortStatusPorts CSRPortStatusPolicy.CSRPortStatusPolicy.
Module Invalid:=CSRPortInvalidForms.CSRPortInvalidForms.
Module Op:=CSRPortOpcode.CSRPortOpcode.
Definition returns (s:Store.t) :=
 let e45348 := branch (active s (45354%num)) None (Some (ReturnS (active s (45354%num)))) in
 let e45120 := branch (active s (45344%num)) e45348 None in
 let e45121 := branch (active s (45128%num)) (Some ReturnM) e45120 in
 let e41752 := branch (active s (45115%num)) e45121 e45120 in
 e41752.
Definition status_rest (s:Store.t) (base:option command) : option command :=
 let e41711 := branch (active s (19315%num)) (Some (Exception (active s (19320%num)) (Store.acc (19164%num) s))) base in
 let e41710 := branch (active s (11610%num)) e41711 None in
 e41710.
Theorem status s : Invalid.disabled s -> status_reference s = status_rest s (returns s).
Proof.
 move=> D.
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
 have He41744: e41744 = e41752 := Invalid.skip s D Op.RW e41754 e41752.
 have He41736: e41736 = e41744 := Invalid.skip s D Op.RS e41746 e41744.
 have He41729: e41729 = e41736 := Invalid.skip s D Op.RC e41738 e41736.
 have He41721: e41721 = e41729 := Invalid.skip s D Op.RWI e41731 e41729.
 have He41713: e41713 = e41721 := Invalid.skip s D Op.RSI e41723 e41721.
 have He19335: e19335 = e41713 := Invalid.skip s D Op.RCI e41715 e41713.
 change (status_rest s e19335 = status_rest s (returns s)).
 rewrite He19335 He41713 He41721 He41729 He41736 He41744.
 reflexivity.
Qed.
Print Assumptions status.
End CSRPortDeniedStatus.
