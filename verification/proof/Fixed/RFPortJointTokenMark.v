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
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits.
Module RFJointTokenMark.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Definition nodes:=[::lo_module_0_stmt_99225;lo_module_0_stmt_99226;lo_module_0_stmt_99228;lo_module_0_stmt_99229;lo_module_0_stmt_99230;lo_module_0_stmt_99231]. 
Lemma checked: all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (r v a:bool):=[::(3616%num,(Fuint 1,[::r]));(3700%num,(Fuint 1,[::v]));(3542%num,(Fuint 1,[::a]))].
Lemma result r v a:let t:=V.run_value_flow (seed r v a) nodes in
 V.check_value_target 3541%num [::~~(r && v) && (a || v)] t.
Proof. destruct r,v,a;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma values r v a:
 V.frontier_facts te s (seed r v a) ->
 Store.acc 3541%num s=[::~~(r && v) && (a || v)].
Proof.
 move=> Facts. have Eq:=equations snap _ checked.
 have L:=result r v a.
 - exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq L).
Qed.
End Run.
Print Assumptions values.
End RFJointTokenMark.
