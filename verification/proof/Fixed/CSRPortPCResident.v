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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot DUTIssuePCContract RFPortJointPC RFPortObservation RFPortProduct
 RFPortJointEntryHistory CSRPortEntryRegister CSRPortPCFlush CSRPortPCPulse CSRPortPCResolved CSRPortPCAdjacency CSRPortPCResolved77.
From NutFixed Require Import CSRPortPCEntry CSRPortPCQueueHistory RFPortCSRHistory CSRPortHistoryExtras PCPortQueue.
Module CSRPortPCResident.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem actual choices init start past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 forall xs final x,
 RFObservation.logged choices start xs final (x::past) ->
 is_zero (Store.acc 7680%num x)=false ->
 exists issue f pkt, RFCSRIssue.issued past=Some issue /\ RFCSRPush.issued f past=Some (pkt,true) /\
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f.
Proof.
 move=> Init. induction past as [|y past IH];move=> xs final x Log Live;
 have [p [prev [i [w [Tail [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log;subst x.
 - have Same:=proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Tail Logic.eq_refl).
   subst prev.
   have [r [At [_ Zero]]]:=CSRPortEntryCold.initial choices _ _ CSRPortEntryRegister.CSRPortEntryRegister.Entry Init.
   have Z:=CSRPortEntryRegister.CSRPortEntryRegister.carry w CSRPortEntryRegister.CSRPortEntryRegister.Entry _ At.
   have ZeroAt:Store.acc 7680%num (C.current_values (view_state w))=[::false]:=Logic.eq_trans Z Zero.
   by rewrite /lane_store ZeroAt in Live.
 case En:(is_zero (Store.acc 8924%num y)).
 - have [q [older [j [v [_ [Y _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail. subst y.
   have [_ Was]:=RFJointEntryHistory.previous v w En Live.
   have [issue [f [pkt [Sel [Push At]]]]]:=IH _ _ _ Tail Was.
   exists issue,f,pkt. cbn [RFCSRIssue.issued RFCSRPush.issued]. rewrite En.
   exact (conj Sel (conj Push At)).
 have [f [pkt [At [_ Push]]]]:=CSRPortPCQueueHistory.CSRPortPCQueueHistory.issue _ _ _ _ _ _ _ Init Tail En.
 exists y,f,pkt. cbn [RFCSRIssue.issued RFCSRPush.issued]. rewrite En.
 exact (conj Logic.eq_refl (conj Push At)).
Qed.
Print Assumptions actual.
End CSRPortPCResident.
