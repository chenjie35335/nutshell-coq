From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortPlainMatch CSRPortPlainEnable CSRPortWritePolicy CSRPortOpcode
 FixedCSRCommon FixedCSRGuards FixedCSRPermit FixedCSRImplemented CSRPortPrivCheck CSRPortTransaction CSRPortData DUTAdd64Cone.
From NutFixed Require Import CSRPortPlainAccess CSRPortPlainOther CSRPortQuietSlots CSRPortPlainChoose
 CSRPortIssueEnable FixedCSRAllowed.
Module CSRPortDeniedStep.
Import CheckerRows.CheckerRows CSRPortOpcode.CSRPortOpcode CSRPortWritePolicy.CSRPortWritePolicy
 CSRPortData.CSRPortData CSRPortPlainAccess.CSRPortPlainAccess CSRPortTransaction.CSRPortTransaction.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma blocked {choices phase states st te}
 (snap:S.snapshot choices phase states st te) f :
 let y:=C.current_values st in
 FixedCSRAllowed.FixedCSRAllowed.invalid y (mapped f) ->
 permit f y=false.
Proof.
 move=> y Bad. have G:=FixedCSRAllowed.FixedCSRAllowed.actual snap (mapped f).
 change (FixedCSRAllowed.FixedCSRAllowed.invalid (C.current_values st) (mapped f)=true) in Bad.
 rewrite Bad in G. unfold y. destruct f;cbn [mapped FixedCSRPermit.FixedCSRPermit.legal] in G;
 unfold permit, active; by rewrite G.
Qed.
Theorem requests {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2) f :
 let x:=C.current_values st0 in let y:=C.current_values st2 in
 CSRPortALU.CSRPortALU.operands x -> fetched f y ->
 Store.acc 78898%num x = Store.acc 19671%num y ->
 size (Store.acc 76658%num x) = 2 ->
 privilege_prior x y -> denied y=true ->
 CSRPortPlainChoose.CSRPortPlainChoose.issue (Some x) y.
Proof.
 move=> x y Oper Fetch Same Width Priv Bad.
 have Ins:ltB (Store.acc 76658%num x) (extract 9 8 (Store.acc 78898%num x))=true.
 { unfold privilege_prior in Priv. rewrite Same Priv. exact Bad. }
 have Off:=CSRPortPrivCheck.CSRPortPrivCheck.blocked_write x Width Ins.
 have Disabled:CSRPortPlainOther.CSRPortPlainOther.disabled (Some x).
 { right. have A:=proj1 (CSRPortIssueEnable.CSRPortIssueEnable.strobes v).
   have B:=proj1 Oper. unfold x in B,Off |- *. rewrite A B. unfold CSRPortIssueEnable.CSRPortIssueEnable.control in Off. by rewrite Off. }
 have Invalid:FixedCSRAllowed.FixedCSRAllowed.invalid y (mapped f).
 { rewrite /FixedCSRAllowed.FixedCSRAllowed.invalid. unfold denied in Bad. by rewrite Bad. }
 have Deny:permit f y=false:=blocked u f Invalid.
 apply CSRPortQuietSlots.CSRPortQuietSlots.requests. move=> n _. split;first exact Disabled.
 by rewrite (route f y n (proj1 Fetch) (proj2 Fetch)) /accepted Deny.
Qed.
Print Assumptions blocked.
Print Assumptions requests.
End CSRPortDeniedStep.
