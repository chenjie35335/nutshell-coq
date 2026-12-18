From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointEntry.
From NutFixed Require Import RFPortJointMulInput RFPortJointMulArm RFPortJointMulFun
 RFPortJointMulReady RFPortJointMulStart RFPortJointMulActive RFPortJointMulAccept RFPortJointMulSelect RFPortJointMulEX.
From NutFixed Require Import RFPortJointMulSignals RFPortJointDivControl RFPortJointDivInput RFPortJointDivTerminal.
Module RFJointDivSignals.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointMulSignals RFJointDivControl.
Definition wants_div s:=valid s && division s.
Definition terminal s:=Store.acc 79712%num s == from_nat 6 63.
Lemma t79724:check_wire S.table S.base 79724%num 3.
Proof. vm_compute;reflexivity. Qed.
Lemma t79607:check_wire S.table S.base 79607%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p79607:chain S.table S.base regs 1 79607%num 79606%num [::19157].
Proof. vm_compute;reflexivity. Qed.
Lemma m79757:check_node dictionary lo_module_0_stmt_19013.
Proof. vm_compute;reflexivity. Qed.
Lemma ready_ok:all (check_node dictionary) ready_nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma control_ok:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma input_div:Store.acc 79607%num s=[::wants_div s].
Proof.
 have A:size (Store.acc 76049%num s) = 1 by rewrite (input snap).
 rewrite (path_value snap _ _ _ _ p79607) (RFJointDivInput.actual snap A (width snap)) (input snap).
 exact (once _).
Qed.
Lemma terminal_div: size (Store.acc 79712%num s) = 6 ->
 TE.vtyp 79757%num te=Fuint 1 /\ Store.acc 79757%num s=[::terminal s].
Proof.
 move=> Len. split;last exact (RFJointDivTerminal.actual snap Len).
 have Y:=proj1 (S.nodes snap _ _ (find_member _ m79757)).
 cbn [LoFirrtl.type_of_fexpr] in Y. rewrite ?(wire snap _ _ RFJointDivTerminal.t79712) in Y. exact Y.
Qed.
Lemma ready_div n:n<5 -> Store.acc 79724%num s=from_nat 3 n -> Store.acc 79638%num s=[::n==0].
Proof.
 move=> Bound State.
 have Front:V.frontier_facts te s (ready_frontier n).
 { constructor;first exact (conj (wire snap _ _ t79724) State). constructor. }
 have Value:=proj2 (ready_value choices phase [::] te s n Bound Front (equations snap _ ready_ok)).
 by rewrite (path_value snap _ _ _ _ RFJointMulAccept.p79638) Value once.
Qed.
Theorem actual n: n<5 -> Store.acc 79724%num s=from_nat 3 n -> size (Store.acc 79712%num s) = 6 ->
 forall id typ word, List.In (id,(typ,word)) (targets n (wants_div s) (terminal s)) ->
 TE.vtyp id te=typ /\ Store.acc id s=word.
Proof.
 move=> Bound State Size.
 have Facts:V.frontier_facts te s (frontier n (wants_div s) (terminal s)).
 { constructor;first exact (conj (wire snap _ _ t79724) State).
   constructor;first exact (conj (wire snap _ _ t79607) input_div).
   constructor;first exact (terminal_div Size).
   constructor;first exact (conj (wire snap _ _ RFJointMulAccept.t79638) (ready_div n Bound State)). constructor. }
 move=> id typ word. exact (control_value choices phase [::] te s n _ _ id typ word Bound Facts (equations snap _ control_ok)).
Qed.
End Run.
Print Assumptions actual.
End RFJointDivSignals.
