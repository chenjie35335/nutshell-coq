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
From NutFixed Require Import RFPortJointBusyOrigin.
Module RFJointReadPrior.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointBusyOrigin.
Definition waiting x:=
 Store.acc 80458%num x=[::true;false] \/ Store.acc 80458%num x=[::false;true].
Lemma busy x:waiting x -> pending x.
Proof. by unfold waiting,pending;case=> ->;discriminate. Qed.
Lemma code finish enable valid reqready ready reqvalid pf partial a b :
 let y:=C.fit (Fuint 2) (from_nat 2 (K.next finish enable valid reqready ready reqvalid pf partial a b)) in
 y=[::true;false] \/ y=[::false;true] ->
 [::a;b]=zeros 2 \/ [::a;b]=[::true;false] \/ ([::a;b]=[::false;true] /\ y=[::false;true]).
Proof.
 cbv zeta.
 destruct a,b.
 - by move=> [Err|Err];discriminate Err.
 - move=> _. right. by left.
 - cbn [K.next]. case: (ready && valid).
   + by destruct partial;move=> [Err|Err];discriminate Err.
   + move=> _. right;right. by split.
 - move=> _. by left.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Theorem source choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 waiting (C.next_registers (view_state view)) ->
 Store.acc 80458%num (lane_store view)=zeros 2 \/
 Store.acc 80458%num (lane_store view)=[::true;false] \/
 (Store.acc 80458%num (lane_store view)=[::false;true] /\
  Store.acc 80458%num (C.next_registers (view_state view))=[::false;true]).
Proof.
 move=> Init Exec Next.
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front Step]]]]]]]]]]] :=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase previous sample states view Init Exec.
 have Curr:Store.acc 80458%num (lane_store view)=[::a;b].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 unfold waiting in Next. rewrite Step in Next. rewrite Curr Step.
 case Low:(is_zero (Store.acc 80175%num (lane_store view))) in Next |- *;last by case:Next;discriminate.
 exact (code _ _ _ _ _ _ _ _ _ _ Next).
Qed.
Print Assumptions source.
End RFJointReadPrior.
