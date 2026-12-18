From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import RFPortJointBits CSRPortModeTypes.
From NutFixed Require Import TLBExecution PCPortRegisters CSRPortModeHistory CSRPortModeDriver CSRPortModeLogic.
Module EventReplayPrivilege.
Import CheckerRows.CheckerRows ForwardNodes.CSRRead ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Definition cases:= [::hit 59893%num (bin (Bcomp Beq) (num 2 [::true;true]) (ref 19164%num));
 hit 59895%num (bin (Bcomp Beq) (num 1 [::true]) (ref 19164%num));
 hit 59896%num (bin (Bcomp Beq) (num 1 [::false]) (ref 19164%num))].
Lemma gates:all (fun b:bool=>b) cases.
Proof. vm_compute;reflexivity. Qed.
Definition matches n tag m:=C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint n) (Fuint 2) tag m).
Lemma tests2 m:size m= 2 ->
 matches 2 [::true;true] m=[::m==from_nat 2 3] /\
 matches 1 [::true] m=[::m==from_nat 2 1] /\
 matches 1 [::false] m=[::m==from_nat 2 0].
Proof. case:m=>[|[] [|[] [|a tl]]];try discriminate;move=> _;repeat split;reflexivity. Qed.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma tests:
 Store.acc 59893%num s=[::Store.acc 19164%num s==from_nat 2 3] /\
 Store.acc 59895%num s=[::Store.acc 19164%num s==from_nat 2 1] /\
 Store.acc 59896%num s=[::Store.acc 19164%num s==from_nat 2 0].
Proof.
 have /andP[M /andP[S0 /andP[U _]]]:=gates.
 have [_ VM]:=ForwardNodes.CSRRead.read snap _ _ M Logic.eq_refl.
 have [_ VS]:=ForwardNodes.CSRRead.read snap _ _ S0 Logic.eq_refl.
 have [_ VU]:=ForwardNodes.CSRRead.read snap _ _ U Logic.eq_refl.
 have W:size (Store.acc 19164%num s) = 2.
 { rewrite (CSRPortModeDriver.CSRPortModeDriver.current snap) /CSRPortModeLogic.CSRPortModeLogic.narrow fit_uint_low size_low. reflexivity. }
 rewrite /bin /num /ref !value_binary !value_literal !value_ref in VM VS VU.
 cbn [LoFirrtl.type_of_fexpr] in VM,VS,VU.
 rewrite !(CSRPortModeTypes.CSRPortModeTypes.t19164 snap) in VM VS VU.
 rewrite VM VS VU. exact (tests2 _ W).
Qed.
End Current.
Theorem previous {choices pa pb prev i a j b}
 (v:edge_view choices pa prev i a) (w:edge_view choices pb a j b):
 let mode:=CSRPortModeLogic.CSRPortModeLogic.reference (lane_store v) in
 Store.acc 59893%num (lane_store w)=[::mode==from_nat 2 3] /\
 Store.acc 59895%num (lane_store w)=[::mode==from_nat 2 1] /\
 Store.acc 59896%num (lane_store w)=[::mode==from_nat 2 0].
Proof.
 rewrite -(CSRPortModeHistory.CSRPortModeHistory.carry_ref v w).
 exact (tests (PCPortRegisters.PCPortRegisters.snap w)).
Qed.
Print Assumptions previous.
End EventReplayPrivilege.
