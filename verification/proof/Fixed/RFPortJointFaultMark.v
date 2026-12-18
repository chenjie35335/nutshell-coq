From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase EventPortCommitRegisters.
From NutFixed Require Import EventPortCommit.
From NutFixed Require Import ForwardNodes CSRPortEntryRegister RFPortJointEntry.
From NutFixed Require Import RFPortJointNoAGates RFPortJointClockPins RFPortJointEntryHistory.
From NutFixed Require Import LSUResponseTransition LSUResponseStateCone LSUResponsePredecessor.
From NutFixed Require Import RFPortJointBusyOrigin RFPortJointTokenReady RFPortJointTokenOutput
 RFPortJointTokenPriorFault LSUResponseRegister.
From NutFixed Require Import LSUResponseRegister.
From NutFixed Require Import RFPortJointExitState LSUWaitStable.
Module RFJointFaultMark.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointBusyOrigin.
Lemma wait_stays finish enable valid reqready ready reqvalid pf partial a b :
 [::a;b]=[::false;true] ->valid=false ->
 C.fit (Fuint 2) (from_nat 2 (K.next finish enable valid reqready ready reqvalid pf partial a b))=[::false;true].
Proof.
 move=> E L. injection E as X Y. subst a b valid.
 by destruct ready.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Theorem next choices init start xs p0 p1 older i0 s0 i1 s1
 (view:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs older ->
 RFJointExitState.coherent (lane_store view) ->
 RFJointExitState.from_cpu (lane_store view) ->
 Store.acc 3542%num (lane_store view)=[::true] ->
 is_zero (Store.acc 1297%num (lane_store view))=true ->
 Store.acc 80458%num (lane_store view)=[::false;true] /\
 Store.acc 80458%num (lane_store w)=[::false;true].
Proof.
 move=> Init Exec [buf [mark [_ [M [Cache [_ Marked]]]]]] Reach Tag Warm.
 rewrite Tag in M. injection M as Same. subst mark.
 have Current:=proj2 (Marked Logic.eq_refl).
 split;first exact Current.
 have Low:is_zero (Store.acc 80175%num (lane_store view))=true.
 { unfold lane_store in Warm |- *.
   by rewrite (path_value (PCPortRegisters.PCPortRegisters.snap view) _ _ _ _ RFJointBusyOrigin.reset)
     (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Warm). }
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front Step]]]]]]]]]]] :=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs p0 older i0 s0 view Init Exec.
 have Input:Store.acc 80161%num (lane_store view)=[::valid].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have Down:valid=false.
 { destruct valid;last reflexivity.
   have R:=Reach (conj (LSUWaitStable.LSUWaitStable.ready_value view) Input).
   have Bad:=proj1 (proj2 (Cache R)). discriminate Bad. }
 have Curr:Store.acc 80458%num (lane_store view)=[::a;b].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have State:=Logic.eq_trans (Logic.eq_sym Curr) Current.
 rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w _ (view_root view)) Step Low.
 exact (wait_stays _ _ _ _ _ _ _ _ _ _ State Down).
Qed.
Print Assumptions next.
End RFJointFaultMark.
