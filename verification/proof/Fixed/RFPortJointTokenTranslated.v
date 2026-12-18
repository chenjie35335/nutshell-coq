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
Module RFJointTokenTranslated.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointBusyOrigin.
Lemma code finish enable valid reqready ready reqvalid pf partial a b :
 [::a;b]=[::true;false] ->
 C.fit (Fuint 2) (from_nat 2 (K.next finish enable valid reqready ready reqvalid pf partial a b))=[::false;true] ->
 finish=true /\ pf=false.
Proof.
 move=> E. injection E as X Y. subst a b.
 by destruct finish,pf;intros;try discriminate.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Theorem translated choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 80458%num (lane_store view)=[::true;false] ->
 Store.acc 80458%num (C.next_registers (view_state view))=[::false;true] ->
 Store.acc 3700%num (lane_store view)=[::true].
Proof.
 move=> Init Exec Current Next.
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front Step]]]]]]]]]]] :=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase previous sample states view Init Exec.
 rewrite Step in Next.
 case Low:(is_zero (Store.acc 80175%num (lane_store view))) in Next;last discriminate.
 have PF:Store.acc 80464%num (lane_store view)=[::pf].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have Done:Store.acc 80154%num (lane_store view)=[::finish].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have Curr:Store.acc 80458%num (lane_store view)=[::a;b].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have State:=Logic.eq_trans (Logic.eq_sym Curr) Current.
 have [Exit Quiet]:=code _ _ _ _ _ _ _ _ _ _ State Next.
 subst finish pf. exact (RFJointTokenReady.ready (PCPortRegisters.PCPortRegisters.snap view) PF Done).
Qed.
Theorem quiet choices init start xs phase previous sample states next sample' states'
 (v:edge_view choices phase previous sample states) (w:edge_view choices next states sample' states'):
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 80458%num (lane_store v)=[::true;false] ->
 Store.acc 80458%num (lane_store w)=[::false;true] ->
 Store.acc 80464%num (lane_store w)=[::false].
Proof.
 move=> Init Trace First Second.
 rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w _ (view_root v)) in Second.
 have Out:=translated choices init start xs _ _ _ _ v Init Trace First Second.
 have [L S0]:=RFJointTokenOutput.clean (PCPortRegisters.PCPortRegisters.snap v) Out.
 exact (RFJointTokenPriorFault.preserved v w L S0).
Qed.
Print Assumptions translated.
Print Assumptions quiet.
End RFJointTokenTranslated.
