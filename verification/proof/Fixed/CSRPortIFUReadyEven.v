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
From NutFixed Require Import CSRPortPCEntry CSRPortIFUQueueEven.
Module CSRPortIFUReadyEven.
Import CSRPortPCEntry.CSRPortPCEntry.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition aligned (stores:seq Store.t):=
 if stores is y::_ then ready y -> lsb (pc (Store.acc 76112%num y))=false else True.
Theorem history choices inputs result start xs final stores :
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final stores ->
 forall rest,samples inputs=cat xs rest -> aligned stores.
Proof.
 move=> Run Init Log. induction Log as [|p prev prior i states st Tail IH Eval Root].
 - by move=> rest _.
 move=> rest Split. have Cut:samples inputs=cat p (i::rest) by rewrite Split -cats1 -catA.
 have Old:=IH _ Cut.
 have [w _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root w) in Root. have E:=Some_inj Root. subst st.
 destruct prior as [|x past].
 - have Same:prev=start.
   { exact (proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Tail Logic.eq_refl)). }
   subst prev.
   unfold ProtocolRun.initial_run in Init.
   have [r [At [_ Zero]]]:=CSRPortEntryCold.initial choices _ _ CSRPortEntryRegister.CSRPortEntryRegister.Entry Init.
   move=> [Ready _].
   have Z:=CSRPortEntryRegister.CSRPortEntryRegister.carry w CSRPortEntryRegister.CSRPortEntryRegister.Entry _ At.
   have ZeroAt:Store.acc 7680%num (C.current_values (view_state w))=[::false]:=Logic.eq_trans Z Zero.
   by rewrite ZeroAt in Ready.
 have [p0 [prev0 [i0 [v [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail. subst x.
 have Here:=RFObservation.append _ _ _ _ _ _ _ _ Tail Eval (view_root w).
 move=> [Live Clear].
 case Enable:(is_zero (Store.acc 8924%num (lane_store v))).
 - have [_ Was]:=RFJointEntryHistory.previous v w Enable Live.
   rewrite (retain v w Enable).
   exact (Old (conj Was (CSRPortPCFlush.CSRPortPCFlush.unflushed v w Live))).
 rewrite (capture v w Enable).
 exact (CSRPortIFUQueueEven.CSRPortIFUQueueEven.issue _ _ _ Run _ Init _ _ _ _ _ _ Split Here Enable).
Qed.
Print Assumptions history.
End CSRPortIFUReadyEven.
