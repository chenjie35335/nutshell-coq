From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUTagTypes CSRPortIFUCacheTypes IBF91Cone CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFUReadyTypes.
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUExchange CSRPortIFUControl CSRPortIFUFlow CSRPortIFURequest CSRPortIFURenew CSRPortIFUIdleSignals.
Module CSRPortIFURelayFacts.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m5847:check_node dictionary lo_module_0_stmt_96674.
Proof. vm_compute;reflexivity. Qed.
Import CSRPortIFUFlow.CSRPortIFUFlow CSRPortIFUControl.CSRPortIFUControl.
Lemma t5842:check_wire S.table S.base 5842%num 1.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUFlagTypes.CSRPortIFUFlagTypes.widths snap).
Lemma direct:vm x=false ->take x=issued x.
Proof.
 move=> Direct.
 have [_ H]:=IBF91Cone.band_value _ _ _ _ 5847%num 5842%num 5845%num
   (wire snap _ _ t5842) (wt 5845%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m5847)).
 have Clear:hazard x=false.
 { unfold vm in Direct. rewrite (CSRPortIFURenew.CSRPortIFURenew.mode v) in Direct.
   unfold lane_store in Direct. by rewrite /hazard /lane_store H Direct andbF. }
 rewrite (accepted v) Direct Clear /issued. unfold vm in Direct. by rewrite Direct.
Qed.
Lemma transfer:vm x=true ->take x=true ->lsb (Store.acc 5709%num x)=true.
Proof.
 move=> Mode Active.
 have H:=proj2 (CSRPortIFURequest.CSRPortIFURequest.accepted v (negbTE Active)).
 unfold vm in Mode. by rewrite Mode in H.
Qed.
Lemma loading_vm:vm x=true ->load x=issued x.
Proof. move=> Mode. rewrite (loading v) /issued. unfold vm in Mode. by rewrite Mode andbC. Qed.
Theorem retiring init start xs:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 vm x=true ->released x=take x.
Proof.
 move=> Init Trace Mode.
 have [A B]:=CSRPortIFUIdleSignals.CSRPortIFUIdleSignals.pins _ _ _ _ _ _ _ _ v Init Trace.
 rewrite (returns v A B) (accepted v) Mode. by case:(hazard x);case:(ready x).
Qed.
Theorem exchange init start xs:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 vm x=true ->issued x=true ->lsb (Store.acc 5709%num x)=true ->take x=true.
Proof.
 move=> Init Trace Mode Launch Old.
 rewrite -(retiring _ _ _ Init Trace Mode) /released.
 rewrite /issued in Launch. unfold vm in Mode. rewrite Mode in Launch.
 by rewrite (CSRPortIFUExchange.CSRPortIFUExchange.full v (proj1 (andP Launch)) Old).
Qed.
End Edge.
Print Assumptions direct.
Print Assumptions exchange.
End CSRPortIFURelayFacts.
