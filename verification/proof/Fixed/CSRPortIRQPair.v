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
Module CSRPortIRQPair.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortTransaction.CSRPortTransaction
 CSRPortIRQPolicy CSRPortIRQSlot.CSRPortIRQSlot CSRPortPlainAccess.CSRPortPlainAccess.





Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition restrictions x y f :=
 forall b n k, target b y=Some (n,k) ->
 CSRPortTargetEnable.CSRPortTargetEnable.writable_mode x f y n /\
 let old:=Store.acc (register b) x in let cmd:=Access k (CSRPortOpcode.CSRPortOpcode.drive f y) in
 if requests_write f y then permitted_source old cmd else no_change old cmd.
Lemma attributes n : List.In n addresses -> CSRPortPermission.CSRPortPermission.writable n /\ (n=384 \/ CSRPortPlainEnable.CSRPortPlainEnable.ordinary n).
Proof.
 unfold addresses;cbn [List.In].
 move=> [<-|[<-|[<-|[<-|[<-|[<-|Bad]]]]]];last contradiction.
 all: split;first (vm_compute;reflexivity).
 all: first [by left|right;vm_compute;reflexivity].
Qed.
Lemma combine x y :
 (forall b, corresponds (Some x) (register b) (dut b) (spec b y)) ->
 RequestsIRQ.issue (Some x) y.
Proof.
 move=> All. exact (conj (All Translation) (conj (All Architecture) (conj (All Enable) (All Pending)))).
Qed.
Lemma pair {choices phase states st te}
 (snap:S.snapshot choices phase states st te) x f :
 let y:=C.current_values st in
 CSRPortPlainFrame.CSRPortPlainFrame.frame x y ->
 fetched f y -> matched f x y -> privilege_prior x y -> denied y=false ->
 restrictions x y f -> RequestsIRQ.issue (Some x) y.
Proof.
 move=> y [V [Flush [Reset [Unit [Width [Len _]]]]]] [Live Code]
   [Same [Op [Expr [_ [Ctrl IP]]]]] Priv Ok Safe.
 have Size:size (Store.acc 79019%num x) = 1 by rewrite Ctrl;exact (CSRPortPlainMatch.CSRPortPlainMatch.control_width x).
 have Mirror:Store.acc 78923%num x=Store.acc 79019%num x by rewrite Ctrl IP.
 apply combine. move=> b.
 rewrite (reference b y f Live Code).
 have Route:=issued b x y Size Len Same Mirror.
 unfold decode in Route |- *.
 case Select:(target b y)=>[[n k]|] in Route |- *.
 - have [Member Hit]:=membership _ _ _ _ Select.
   have [Write Kind]:=attributes n Member.
   have Addr:=selected_address y n Len Hit.
   have Permit:CSRPortWritePolicy.CSRPortWritePolicy.permit f y=(~~denied y && requests_write f y):=CSRPortPermission.CSRPortPermission.access snap f n Write Addr.
   have Address:Store.acc 78898%num x=from_nat 12 n by rewrite Same Addr.
   have Mode:CSRPortPlainEnable.CSRPortPlainEnable.privileged x n.
   { split; first exact Width. unfold privilege_prior in Priv. rewrite Priv -Addr. exact Ok. }
   have [Satp SafeCmd]:=Safe b n k Select.
   have Issue:CSRPortPlainEnable.CSRPortPlainEnable.issued x:=conj V (conj Flush Reset).
   have Armed:CSRPortIssueEnable.CSRPortIssueEnable.control x=[::true].
   { case:Kind=>[Sat|Ordinary].
     - subst n. apply (CSRPortTargetEnable.CSRPortTargetEnable.satp x f Issue Mode Unit Op Address). rewrite Expr. exact (Satp Logic.eq_refl).
     - exact (CSRPortPlainEnable.CSRPortPlainEnable.legal x n f Issue Mode Ordinary Unit Op Address). }
   rewrite /CSRPortIRQRoute.CSRPortIRQRoute.writing /active Reset Ctrl Armed Expr in Route.
   change (dut b x=Some (Access k (CSRPortOpcode.CSRPortOpcode.drive f y))) in Route.
   rewrite Permit Ok. case Request:(requests_write f y) in SafeCmd |- *.
   + left. exact (conj Route SafeCmd).
   + right. exists x,(Access k (CSRPortOpcode.CSRPortOpcode.drive f y)). exact (conj Logic.eq_refl (conj Route (conj SafeCmd Logic.eq_refl))).
 - have Empty:(if CSRPortWritePolicy.CSRPortWritePolicy.permit f y then @None command else None)=None by case:(CSRPortWritePolicy.CSRPortWritePolicy.permit f y). rewrite Empty.
   have Off:dut b x=None by rewrite Route;case:(CSRPortIRQRoute.CSRPortIRQRoute.writing x).
   left. exact (conj Off Logic.I).
Qed.
Print Assumptions pair.
End CSRPortIRQPair.
