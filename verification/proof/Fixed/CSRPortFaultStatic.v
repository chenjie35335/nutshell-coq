From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import EventPortMuxLogic EventPortMuxCertificate.
From NutFixed Require Import EventPortShared CSRPortFaultFold CSRPortFaultGate CSRPortFaultTests
 FixedCSRSelect FixedCSRAllowed FixedCSRImplemented FixedCSRCommon.
Module CSRPortFaultStatic.
Import EventPortMuxLogic.EventPortMuxLogic EventPortShared.EventPortShared
 FixedCSRCommon.FixedCSRCommon.
Definition others f:= match f with
 | RW=>[::28418%num;26247%num;24051%num;21887%num;19553%num]
 | RS=>[::30588%num;26247%num;24051%num;21887%num;19553%num]
 | RC=>[::30588%num;28418%num;24051%num;21887%num;19553%num]
 | RWI=>[::30588%num;28418%num;26247%num;21887%num;19553%num]
 | RSI=>[::30588%num;28418%num;26247%num;24051%num;19553%num]
 | RCI=>[::30588%num;28418%num;26247%num;24051%num;21887%num]
 end.
Definition allow f := FixedCSRImplemented.FixedCSRImplemented.port (FixedCSRImplemented.FixedCSRImplemented.writer f).
Definition reject := CSRPortFaultGate.CSRPortFaultGate.fault.
Definition off f := (50243%num :: reject f :: others f) ++ CSRPortFaultTests.CSRPortFaultTests.others.
Lemma done_flag f : 19315%num \in CSRPortFaultFold.CSRPortFaultFold.disabled [::allow f] (off f) [::0%num;65189%num] gates.
Proof. destruct f;vm_compute;reflexivity. Qed.
Definition page:seq gate:=[::((65829%num,11610%num),(65831%num,65830%num));
 ((65828%num,0%num),(65829%num,65829%num)); ((65830%num,0%num),(0%num,0%num));
 ((65831%num,65728%num),(65832%num,65830%num)); ((65832%num,65739%num),(65830%num,1%num));
 ((65189%num,65728%num),(65727%num,0%num)); ((65727%num,65739%num),(0%num,1%num))].
Lemma pages:all (fun g=>g \in gates) page.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.type_env TE.vtyp gates.
Section Runtime.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma location g:List.In g page -> holds s g.
Proof.
 move=> I. exact (actual snap g (in_seq _ _ _ (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pages I))).
Qed.
Lemma fetch : test s 11610%num=true -> read s 65828%num=false -> read s 65189%num=false.
Proof.
 move=> Live No.
 have E0:read s 65829%num=(if test s 11610%num then read s 65831%num else read s 65830%num):=location ((65829%num,11610%num),(65831%num,65830%num)) ltac:(do 0 right;by left).
 have E1:read s 65828%num=(if test s 0%num then read s 65829%num else read s 65829%num):=location ((65828%num,0%num),(65829%num,65829%num)) ltac:(do 1 right;by left).
 have E2:read s 65830%num=(if test s 0%num then read s 0%num else read s 0%num):=location ((65830%num,0%num),(0%num,0%num)) ltac:(do 2 right;by left).
 have E3:read s 65831%num=(if test s 65728%num then read s 65832%num else read s 65830%num):=location ((65831%num,65728%num),(65832%num,65830%num)) ltac:(do 3 right;by left).
 have E4:read s 65832%num=(if test s 65739%num then read s 65830%num else read s 1%num):=location ((65832%num,65739%num),(65830%num,1%num)) ltac:(do 4 right;by left).
 have E5:read s 65189%num=(if test s 65728%num then read s 65727%num else read s 0%num):=location ((65189%num,65728%num),(65727%num,0%num)) ltac:(do 5 right;by left).
 have E6:read s 65727%num=(if test s 65739%num then read s 0%num else read s 1%num):=location ((65727%num,65739%num),(0%num,1%num)) ltac:(do 6 right;by left).
 rewrite E1 E0 Live E3 E4 E2 in No. rewrite E5 E6.
 case:(test s 65728%num) in No |- *;last reflexivity.
 by case:(test s 65739%num) in No |- *.
Qed.
End Runtime.
Print Assumptions done_flag.
Print Assumptions fetch.
End CSRPortFaultStatic.
