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
From NutFixed Require Import RFPortJointBusyOrigin RFPortJointTokenVM
 RFPortJointTokenPriorFault LSUResponseRegister.
Module RFJointTokenFirst.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointBusyOrigin.
Lemma entry finish enable valid reqready ready reqvalid pf partial a b :
 [::a;b]=zeros 2 ->
 C.fit (Fuint 2) (from_nat 2 (K.next finish enable valid reqready ready reqvalid pf partial a b))<>zeros 2 ->
 reqready=true /\ reqvalid=true.
Proof.
 move=> E. change ([::a;b]=[::false;false]) in E. injection E as X Y. subst a b.
 destruct reqready,reqvalid;move=> H;first by split.
 all: exfalso;apply H;reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Theorem capture choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 80458%num (lane_store view)=zeros 2 ->
 pending (C.next_registers (view_state view)) ->
 Store.acc 80162%num (lane_store view)=[::true] /\
 Store.acc 80196%num (lane_store view)=[::true] /\
 (Store.acc 80157%num (lane_store view)=[::false] \/
  (Store.acc 80464%num (lane_store view)=[::false] /\
   Store.acc 4301%num (lane_store view)=[::false] /\ Store.acc 4299%num (lane_store view)=[::false])).
Proof.
 move=> Init Exec Current Next.
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front Step]]]]]]]]]]] :=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase previous sample states view Init Exec.
 unfold pending in Next. rewrite Step in Next.
 case Low:(is_zero (Store.acc 80175%num (lane_store view))) in Next;last by exfalso;apply Next.
 have V:Store.acc 80196%num (lane_store view)=[::reqvalid].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have R0:Store.acc 80162%num (lane_store view)=[::reqready].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have E:Store.acc 80157%num (lane_store view)=[::enable].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have Curr:Store.acc 80458%num (lane_store view)=[::a;b].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have State:=Logic.eq_trans (Logic.eq_sym Curr) Current.
 have [Ack Send]:=entry _ _ _ _ _ _ _ _ _ _ State Next.
 subst reqready reqvalid. split;first exact R0. split;first exact V.
 destruct enable;last exact (or_introl E).
 right. exact (RFJointTokenVM.clean (PCPortRegisters.PCPortRegisters.snap view) E R0 V).
Qed.
Print Assumptions capture.
End RFJointTokenFirst.
