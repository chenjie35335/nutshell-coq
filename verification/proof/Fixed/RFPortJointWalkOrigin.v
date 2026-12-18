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
From NutFixed Require Import LSURequestCapture.
From NutFixed Require Import RFPortJointHitOrigin RFPortJointPageState.
Module RFJointWalkOrigin.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointBusyOrigin.
(* With a non-idle predecessor, only translation itself can produce state 1. *)
Lemma continue finish enable valid reqready ready reqvalid pf partial a b :
 [::a;b]<>zeros 2 ->
 C.fit (Fuint 2) (from_nat 2 (K.next finish enable valid reqready ready reqvalid pf partial a b))=[::true;false] ->
 [::a;b]=[::true;false].
Proof.
 destruct b,a;try (move=> H;exfalso;apply H;reflexivity).
 - discriminate.
 - destruct ready,valid,partial;discriminate.
 - reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Theorem predecessor choices init start xs p0 previous i0 s0
 (view:edge_view choices p0 previous i0 s0):
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 80458%num (C.next_registers (view_state view))=[::true;false] ->
 Store.acc 80464%num (lane_store view)=[::false] /\
 (pending (lane_store view) -> Store.acc 80458%num (lane_store view)=[::true;false]).
Proof.
 move=> Init Exec Next.
 have Busy:pending (C.next_registers (view_state view)) by unfold pending;rewrite Next;discriminate.
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front Step]]]]]]]]]]] :=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs p0 previous i0 s0 view Init Exec.
 rewrite Step in Next.
 case Low:(is_zero (Store.acc 80175%num (lane_store view))) in Next;last by discriminate.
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
 have Prior:pending (lane_store view) -> Store.acc 80458%num (lane_store view)=[::true;false].
 { unfold pending. rewrite Curr. move=> Old. exact (continue _ _ _ _ _ _ _ _ _ _ Old Next). }
 split;last exact Prior.
 case E0:(Store.acc 80458%num (lane_store view)==zeros 2).
 - have State:=Logic.eq_trans (Logic.eq_sym Curr) (elimT eqP E0).
   have [Ack [Send VM]]:=RFJointHitOrigin.new_entry _ _ _ _ _ _ _ _ _ _ State Next.
   subst reqready reqvalid enable.
   exact (proj1 (RFJointTokenVM.clean (PCPortRegisters.PCPortRegisters.snap view) E R0 V)).
 - have Old:pending (lane_store view) by move=> H;rewrite H eqxx in E0.
   have One:=Prior Old.
   have [p PF]:=RFJointClockPins.bit _ (proj2 (RFJointClockPins.a80464 (PCPortRegisters.PCPortRegisters.snap view))).
   destruct p;last exact PF.
   have Cases:=RFJointPageState.alternatives choices init start xs p0 previous i0 s0 view Init Exec Busy PF.
   rewrite One in Cases. by case:Cases=>Bad;discriminate Bad.
Qed.
Print Assumptions predecessor.
End RFJointWalkOrigin.
