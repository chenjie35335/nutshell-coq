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
Module CSRPortPCEntry.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition ready y := is_zero (Store.acc 7680%num y)=false /\ is_zero (Store.acc 8559%num y)=true.
Definition demand x y past:=
 ready y -> is_zero (Store.acc 8924%num x)=false ->
 pc (C.fit (Fuint 39) (Store.acc 8977%num x))=
  if fires y then pc (Store.acc 8406%num x) else pending (x::past).
Definition tracks (stores:seq Store.t):=
 if stores is y::_ then ready y -> pc (Store.acc 76112%num y)=pending stores else True.
Section Pair.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Lemma retain :
 is_zero (Store.acc 8924%num x)=true ->
 Store.acc 76112%num y=Store.acc 76112%num x.
Proof.
 move=> Off. have Hold:=DUTIssuePCContract.DUTIssuePCContract.issue_pc_hold_two_views _ _ _ _ _ _ _ _ v w Off.
 have A:=path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) _ _ _ _ RFJointPC.ex_path.
 have B:=path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap w) _ _ _ _ RFJointPC.ex_path.
 unfold lane_store in Hold |- *.
 by rewrite B Hold A ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma capture :
 is_zero (Store.acc 8924%num x)=false ->
 Store.acc 76112%num y=C.fit (Fuint 39) (Store.acc 8977%num x).
Proof.
 move=> On. have Step:=DUTIssuePCContract.DUTIssuePCContract.issue_pc_two_views _ _ _ _ _ _ _ _ v w On.
 have B:=path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap w) _ _ _ _ RFJointPC.ex_path.
 unfold lane_store in Step |- *.
 by rewrite B Step ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma advance past :
 tracks (x::past) -> demand x y past -> tracks (y::x::past).
Proof.
 move=> Prev Input [Live Clear].
 change (pc (Store.acc 76112%num y)=if fires y then next y (x::past) else pending (x::past)).
 case Enable:(is_zero (Store.acc 8924%num x)).
 - have [Stop Was]:=RFJointEntryHistory.previous v w Enable Live.
   rewrite (retain Enable) (CSRPortPCFlush.CSRPortPCFlush.no_write v w Stop).
   exact (Prev (conj Was (CSRPortPCFlush.CSRPortPCFlush.unflushed v w Live))).
 rewrite (capture Enable) (Input (conj Live Clear) Enable) /next Clear. reflexivity.
Qed.
End Pair.
Definition issued choices inputs :=
 forall start xs final y x past rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::x::past) ->
 tracks (x::past) -> demand x y past.
Theorem history choices inputs start xs final stores :
 issued choices inputs -> ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final stores ->
 forall rest,samples inputs=cat xs rest -> tracks stores.
Proof.
 move=> Issue Init Log. induction Log as [|p prev prior i states st Tail IH Eval Root].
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
 exact (advance v w past Old (Issue _ _ _ _ _ _ _ Init Split Here Old)).
Qed.
Print Assumptions history.
End CSRPortPCEntry.
