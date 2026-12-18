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
Module RFJointTokenGateBits.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Definition nodes:=[::lo_module_0_stmt_97998;lo_module_0_stmt_97999;lo_module_0_stmt_98000;lo_module_0_stmt_98001;lo_module_0_stmt_98002;lo_module_0_stmt_98003;lo_module_0_stmt_98004]. 
Lemma checked: all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (c x y l j:bool):=[::(4938%num,(Fuint 1,[::c]));(3643%num,(Fuint 1,[::x]));(3642%num,(Fuint 1,[::y]));(4301%num,(Fuint 1,[::l]));(4299%num,(Fuint 1,[::j]))].
Lemma result c x y l j:let t:=V.run_value_flow (seed c x y l j) nodes in
 V.check_value_target 4326%num [::c && ((~~(x || y) && ~~l) && ~~j)] t.
Proof. destruct c,x,y,l,j;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma values c x y l j:
 V.frontier_facts te s (seed c x y l j) ->
 Store.acc 4326%num s=[::c && ((~~(x || y) && ~~l) && ~~j)].
Proof.
 move=> Facts. have Eq:=equations snap _ checked.
 have L:=result c x y l j.
 - exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq L).
Qed.
End Run.
Print Assumptions values.
End RFJointTokenGateBits.
