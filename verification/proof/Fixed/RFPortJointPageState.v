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
From NutFixed Require Import RFPortJointBusyOrigin RFPortJointPageFinish.
Module RFJointPageState.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFJointBusyOrigin.
Lemma avoid enable valid reqready ready reqvalid partial a b :
 C.fit (Fuint 2) (from_nat 2 (K.next true enable valid reqready ready reqvalid true partial a b))<>zeros 2 ->
 a=false.
Proof.
 case:a;last reflexivity. by case:b;intros Bad;exfalso;apply Bad.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Theorem alternatives choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 pending (C.next_registers (view_state view)) ->
 Store.acc 80464%num (lane_store view)=[::true] ->
 Store.acc 80458%num (lane_store view)=zeros 2 \/
 Store.acc 80458%num (lane_store view)=[::false;true].
Proof.
 move=> Init Exec Next.
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front Step]]]]]]]]]]] :=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase previous sample states view Init Exec.
 unfold pending in Next. rewrite Step in Next.
 case Low:(is_zero (Store.acc 80175%num (lane_store view))) in Next;last by exfalso;apply Next.
 move=> Fire.
 have Fin:=RFJointPageFinish.finish (PCPortRegisters.PCPortRegisters.snap view) Fire.
 have PF:Store.acc 80464%num (lane_store view)=[::pf].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have Done:Store.acc 80154%num (lane_store view)=[::finish].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have Curr:Store.acc 80458%num (lane_store view)=[::a;b].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have A:pf=true by injection (Logic.eq_trans (Logic.eq_sym PF) Fire).
 have B:finish=true by injection (Logic.eq_trans (Logic.eq_sym Done) Fin).
 subst pf finish. have High:=avoid _ _ _ _ _ _ _ _ Next.
 rewrite Curr High. by destruct b;[right|left].
Qed.
Print Assumptions alternatives.
End RFJointPageState.
