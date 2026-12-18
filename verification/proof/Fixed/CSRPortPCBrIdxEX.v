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
From NutFixed Require Import TLBExecution RFPortObservation RFPortCSRHistory CSRPortHistoryExtras PCPortQueue
 RFPortJointPCDual RFPortJointPCFields CSRPortPCBrIdxDual CSRPortPCBrIdxFields CSRPortPCBrIdxCapture CSRPortPCBrIdxStore
 CSRPortPCFIFO CSRPortPCQueueHistory.
Module CSRPortPCBrIdxEX.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane CSRPortPCFIFO.CSRPortPCFIFO.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Live.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Theorem hold :pop x=false -> Store.acc 76079%num y=Store.acc 76079%num x.
Proof.
 move=> Off. have H:=CSRPortPCBrIdxCapture.CSRPortPCBrIdxCapture.step v w CSRPortPCBrIdxStore.CSRPortPCBrIdxStore.Out.
 unfold CSRPortPCBrIdxCapture.CSRPortPCBrIdxCapture.captured in H.
 cbn [CSRPortPCBrIdxStore.CSRPortPCBrIdxStore.enable] in H.
 rewrite (negbFE Off) in H. exact H.
Qed.
Theorem packet init start xs past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs s0 (x::past) ->
 pop x=true ->
 exists p,walk past=Some(p,true)::behead (walk past) /\
 C.fit (Fuint 39) (Store.acc 8977%num x)=C.fit (Fuint 39) (Store.acc 3387%num p) /\
 Store.acc 76079%num y=C.fit (Fuint 4) (Store.acc 3354%num p).
Proof.
 move=> Init Log Pop. have Hit:=negbTE Pop.
 have [f [p [Ptr [W Written]]]]:=CSRPortPCQueueHistory.CSRPortPCQueueHistory.issue _ _ _ _ _ _ _ Init Log Hit.
 have Issued:RFCSRIssue.issued (x::past)=Some x by rewrite /= Hit.
 have Head:RFCSRPush.issued f (x::past)=Some (p,true).
 { cbn [RFCSRPush.issued]. by rewrite Hit. }
 have PC:=RFJointPCFields.fields _ _ _ _ _ _ _ Issued Head Ptr _ _ Log.
 have PN:=PCBrIdxFields.fields _ _ _ _ _ _ _ Issued Head Ptr _ _ Log.
 have H:=CSRPortPCBrIdxCapture.CSRPortPCBrIdxCapture.step v w CSRPortPCBrIdxStore.CSRPortPCBrIdxStore.Out.
 unfold CSRPortPCBrIdxCapture.CSRPortPCBrIdxCapture.captured in H.
 cbn [CSRPortPCBrIdxStore.CSRPortPCBrIdxStore.enable] in H.
 rewrite Hit in H.
 change (Store.acc 76079%num y=C.fit (Fuint 4) (Store.acc 8944%num x)) in H.
 exists p. split;first exact W. split.
 - rewrite PC. exact (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
 rewrite H PN. exact (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
End Live.
Print Assumptions packet.
Print Assumptions hold.
End CSRPortPCBrIdxEX.
