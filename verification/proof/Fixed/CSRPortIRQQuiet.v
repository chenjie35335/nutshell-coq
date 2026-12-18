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
From NutFixed Require Import CSRPortPlainAccess FixedCSRAllowed.
From NutFixed Require Import FixedCSRPresence.
From NutFixed Require Import CSRPortIRQSlot CSRPortIRQRoute CSRPortIRQPolicy CSRPortRequestsState
 CSRPortTargetEnable CSRPortPlainFrame CSRPortPermission.
From NutFixed Require Import CSRPortIRQPair CSRPortIRQIdle CSRPortPlainOther CSRPortIssueEnable
 CSRPortActivity CSRPortInvalidForms CSRPortIRQIntent CSRPortSelectors.
Module CSRPortIRQQuiet.
Import CSRPortIRQInstructions CSRPortActivity.CSRPortActivity.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortTransaction.CSRPortTransaction
 CSRPortIRQPolicy CSRPortIRQSlot.CSRPortIRQSlot CSRPortPlainAccess.CSRPortPlainAccess.





Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma decide y : selected y \/ ~selected y.
Proof.
 unfold selected.
 case A:(target Translation y)=>[[n k]|];first (left;exists Translation,n,k;exact A).
 case B:(target Architecture y)=>[[n k]|];first (left;exists Architecture,n,k;exact B).
 case E:(target Enable y)=>[[n k]|];first (left;exists Enable,n,k;exact E).
 case P:(target Pending y)=>[[n k]|];first (left;exists Pending,n,k;exact P).
 right. move=> [[] [n [k G]]];by [rewrite A in G|rewrite B in G|rewrite E in G|rewrite P in G].
Qed.
Lemma away x y f :
 fetched f y -> CSRPortSelectors.CSRPortSelectors.aligned x y ->
 Store.acc 78923%num x=Store.acc 79019%num x ->
 ~selected y -> RequestsIRQ.issue (Some x) y.
Proof.
 move=> [Live Code] [Same [Len Width]] IP Other. apply CSRPortIRQPair.CSRPortIRQPair.combine. move=> b.
 have Rt:=issued b x y Width Len Same IP. rewrite (reference b y f Live Code).
 have Off:target b y=None.
 { case Eq:(target b y)=>[[n k]|];last reflexivity. exfalso. apply Other. by exists b,n,k. }
 unfold decode in Rt |- *. rewrite Off in Rt |- *.
 have Idle:dut b x=None by rewrite Rt;case:(CSRPortIRQRoute.CSRPortIRQRoute.writing x).
 case:(CSRPortWritePolicy.CSRPortWritePolicy.permit f y);left;exact (conj Idle Logic.I).
Qed.
Lemma fault {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2) f :
 let x:=C.current_values st0 in let y:=C.current_values st2 in
 fetched f y -> CSRPortPlainOther.CSRPortPlainOther.disabled (Some x) ->
 (selected y -> denied y=false -> requests_write f y=true -> False) ->
 RequestsIRQ.issue (Some x) y.
Proof.
 move=> x y [Live Code] Idle Limit.
 have IPeq:Store.acc 78923%num x=Store.acc 79019%num x := proj2 (CSRPortIssueEnable.CSRPortIssueEnable.strobes v).
 have Dsatp : previous (Some x) satp_issue = None.
 { change (satp_issue x = None).
   unfold satp_issue, CSRPortWindow.CSRPortWindow.reset. case:Idle=>[Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Dmisa : previous (Some x) misa_issue = None.
 { change (misa_issue x = None).
   unfold misa_issue, CSRPortWindow.CSRPortWindow.reset. case:Idle=>[Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Dsie : previous (Some x) sie_issue = None.
 { change (sie_issue x = None).
   unfold sie_issue, CSRPortWindow.CSRPortWindow.reset. case:Idle=>[Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Dsip : previous (Some x) sip_issue = None.
 { change (sip_issue x = None).
   unfold sip_issue, CSRPortWindow.CSRPortWindow.reset. case:Idle=>[Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite IPeq !(disabled _ _ Write). reflexivity. }
 apply CSRPortIRQPair.CSRPortIRQPair.combine. move=> b.
 have Off:previous (Some x) (dut b)=None.
 { destruct b;[exact Dsatp|exact Dmisa|exact Dsie|exact Dsip]. }
 rewrite (reference b y f Live Code).
 have Quiet: (if CSRPortWritePolicy.CSRPortWritePolicy.permit f y then decode b y (CSRPortOpcode.CSRPortOpcode.drive f y) else None) = None.
 { unfold decode. case E:(target b y)=>[[n k]|];last by case:(CSRPortWritePolicy.CSRPortWritePolicy.permit f y).
   have [Member Hit]:=membership _ _ _ _ E.
   have Addr:=selected_address y n (proj2 (FixedCSRGuards.FixedCSRGuards.address u)) Hit.
   have Write:=proj1 (CSRPortIRQPair.CSRPortIRQPair.attributes _ Member).
   have P:CSRPortWritePolicy.CSRPortWritePolicy.permit f y=(~~denied y && requests_write f y):=CSRPortPermission.CSRPortPermission.access u f n Write Addr.
   rewrite P. case Bad:(denied y);first reflexivity.
   case Request:(requests_write f y);last reflexivity.
   exfalso. refine (Limit _ Bad Request). by exists b,n,k. }
 rewrite Quiet. left. exact (conj Off Logic.I).
Qed.
Lemma denied_step {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2) f :
 let x:=C.current_values st0 in let y:=C.current_values st2 in
 CSRPortALU.CSRPortALU.operands x -> fetched f y -> Store.acc 78898%num x=Store.acc 19671%num y ->
 size (Store.acc 76658%num x) = 2 ->
 privilege_prior x y -> denied y=true ->
 RequestsIRQ.issue (Some x) y.
Proof.
 move=> x y Oper Fetch Same Width Priv Bad.
 have Ins:ltB (Store.acc 76658%num x) (extract 9 8 (Store.acc 78898%num x))=true.
 { unfold privilege_prior in Priv. rewrite Same Priv. exact Bad. }
 have Off:=CSRPortPrivCheck.CSRPortPrivCheck.blocked_write x Width Ins.
 have Idle:CSRPortPlainOther.CSRPortPlainOther.disabled (Some x).
 { right. have A:=proj1 (CSRPortIssueEnable.CSRPortIssueEnable.strobes v). have B:=proj1 Oper.
   unfold x in B,Off |- *. rewrite A B. unfold CSRPortIssueEnable.CSRPortIssueEnable.control in Off. by rewrite Off. }
 have Invalid:FixedCSRAllowed.FixedCSRAllowed.invalid y (mapped f).
 { rewrite /FixedCSRAllowed.FixedCSRAllowed.invalid. unfold denied in Bad. by rewrite Bad. }
 apply (CSRPortIRQIdle.CSRPortIRQIdle.deny v y Idle). right.
 exact (CSRPortInvalidForms.CSRPortInvalidForms.actual u f (proj2 Fetch) Invalid).
Qed.
Print Assumptions away.
Print Assumptions fault.
Print Assumptions denied_step.
End CSRPortIRQQuiet.
