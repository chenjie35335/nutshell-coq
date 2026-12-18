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
From NutFixed Require Import CSRPortActiveState CSRPortDeniedStatus CSRPortStatus CSRPortRequestsState CSRPortActivity CSRPortPlainOther.
Module CSRPortStatusEvent.
Import CSRPortStatusIntent.CSRPortStatusInstructions CSRPortALU.CSRPortALU CSRPortWindow.CSRPortWindow
 CSRPortStatusPolicy.CSRPortStatusPolicy CSRPortStatusRelaxed CSRPortDeniedStatus.CSRPortDeniedStatus.
Definition trap x y :=
 active x 76042%num=false /\ active x 77895%num=true /\ active y 11610%num=true /\
 active y 19315%num=true /\ active x 77999%num=active y 19320%num /\
 Store.acc 76658%num x=Store.acc 19164%num y.
Lemma exception_commit x y : trap x y -> RequestsStatus.issue (Some x) y.
Proof.
 move=> [Reset [Trap [Live [Fault [Dest Priv]]]]].
 unfold RequestsStatus.issue. left.
 pose e45348 := branch (active y (45354%num)) None (Some (ReturnS (active y (45354%num)))).
 pose e45120 := branch (active y (45344%num)) e45348 None.
 pose e45121 := branch (active y (45128%num)) (Some ReturnM) e45120.
 pose e41752 := branch (active y (45115%num)) e45121 e45120.
 pose e41756 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 768)))) (Some (Machine (op0 y))) e41752.
 pose e41755 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op0 y))) e41756.
 pose e41754 := branch (active y (30706%num)) e41755 e41752.
 pose e41753 := branch (active y (30666%num)) e41754 e41752.
 pose e41744 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) y)))) e41753 e41752.
 pose e41749 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 768)))) (Some (Machine (op1 y))) e41744.
 pose e41748 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op1 y))) e41749.
 pose e41747 := branch (active y (28545%num)) e41748 e41744.
 pose e41746 := branch (active y (28538%num)) e41747 e41744.
 pose e41745 := branch (active y (28500%num)) e41746 e41744.
 pose e41736 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) y)))) e41745 e41744.
 pose e41741 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 768)))) (Some (Machine (op2 y))) e41736.
 pose e41740 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op2 y))) e41741.
 pose e41739 := branch (active y (26375%num)) e41740 e41736.
 pose e41738 := branch (active y (26368%num)) e41739 e41736.
 pose e41737 := branch (active y (26329%num)) e41738 e41736.
 pose e41729 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) y)))) e41737 e41736.
 pose e41733 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 768)))) (Some (Machine (op3 y))) e41729.
 pose e41732 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op3 y))) e41733.
 pose e41731 := branch (active y (24168%num)) e41732 e41729.
 pose e41730 := branch (active y (24129%num)) e41731 e41729.
 pose e41721 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) y)))) e41730 e41729.
 pose e41726 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 768)))) (Some (Machine (op4 y))) e41721.
 pose e41725 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op4 y))) e41726.
 pose e41724 := branch (active y (22008%num)) e41725 e41721.
 pose e41723 := branch (active y (22003%num)) e41724 e41721.
 pose e41722 := branch (active y (21965%num)) e41723 e41721.
 pose e41713 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) y)))) e41722 e41721.
 pose e41718 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 768)))) (Some (Machine (op5 y))) e41713.
 pose e41717 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) y) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op5 y))) e41718.
 pose e41716 := branch (active y (19676%num)) e41717 e41713.
 pose e41715 := branch (active y (19670%num)) e41716 e41713.
 pose e41714 := branch (active y (19631%num)) e41715 e41713.
 pose e19335 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) y)))) e41714 e41713.
 have Ref:status_reference y=Some (Exception (active y 19320%num) (Store.acc 19164%num y)).
 { change (status_rest y e19335=Some (Exception (active y 19320%num) (Store.acc 19164%num y))).
   unfold status_rest,branch. by rewrite Live Fault. }
 rewrite Ref. split;last exact Logic.I.
 change (status_issue x = Some (Exception (active y 19320%num) (Store.acc 19164%num y))).
 unfold status_issue,reset,choose. by rewrite Reset Trap Dest Priv.
Qed.
Definition no_return x :=
 active x 78033%num=false /\ active x 78131%num=false /\ active x 78233%num=false.
Definition back x y :=
 active x 78033%num=false /\
 active x 78131%num=(active y 45344%num && ~~active y 45354%num) /\
 active x 78233%num=(active y 45115%num && active y 45128%num) /\
 (active x 78131%num=true -> active y 45115%num=false /\ nth false (Store.acc 76599%num x) 17=false).
Lemma retire x y :
 active x 76042%num=false -> active x 77895%num=false ->
 active y 11610%num=true -> active y 19315%num=false ->
 is_zero (Store.acc 79019%num x)=true -> CSRPortInvalidForms.CSRPortInvalidForms.disabled y ->
 back x y -> RequestsStatus.issue (Some x) y.
Proof.
 move=> Reset Trap Live NoFault Idle Block [U [S [M Prior]]].
 unfold RequestsStatus.issue. rewrite (status y Block). left.
 unfold status_rest,returns,branch.
 rewrite Live NoFault. unfold previous,status_issue,reset,choose.
 rewrite Reset Trap U !(CSRPortActivity.CSRPortActivity.disabled _ _ Idle).
 case SS:(active x 78131%num).
 - have [NoM Layout]:=Prior SS. rewrite SS in S.
   have /andP [IsS NotBlocked]:=Logic.eq_sym S.
   rewrite NoM IsS (negbTE NotBlocked). split;first reflexivity. exact (conj Logic.eq_refl Layout).
 - rewrite SS in S. rewrite M. case A:(active y 45115%num);case B:(active y 45128%num);
     case C:(active y 45344%num) in S |- *;case D:(active y 45354%num) in S |- *;
     try discriminate.
   all: split;[reflexivity|exact Logic.I].
Qed.
Lemma uncommitted x y :
 active y 11610%num=false -> CSRPortPlainOther.CSRPortPlainOther.disabled (Some x) ->
 (active x 76042%num=false -> active x 77895%num=false /\ no_return x) ->
 RequestsStatus.issue (Some x) y.
Proof.
 move=> Low Idle Clear.
 unfold RequestsStatus.issue. left.
 have Ref:status_reference y=None.
 { change (ActiveStatus.status_enabled y (active y 11610%num)=None). by rewrite Low. }
 rewrite Ref. split;last exact Logic.I.
 change (status_issue x=None). unfold status_issue,reset,choose.
 case R:(active x 76042%num);first reflexivity.
 have [Trap [U [S M]]]:=Clear R.
 case:Idle=>[Reset|Off];first by rewrite R in Reset.
 by rewrite Trap U S M !(CSRPortActivity.CSRPortActivity.disabled _ _ Off).
Qed.
Print Assumptions exception_commit.
Print Assumptions retire.
Print Assumptions uncommitted.
End CSRPortStatusEvent.
