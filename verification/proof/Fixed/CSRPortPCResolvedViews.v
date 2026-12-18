From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortData CSRPortDecode TLBExecution ActualEdgeSnapshot
 CSRPortModeTime CSRPortTrapPC RFPortRun RFPortObservation.
From NutFixed Require Import RFPortJointPC PCPortQueue CommitPCContract WBUPCContract RFPortProduct CSRPortPCResolved.
Module CSRPortPCResolvedViews.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPCResolved.CSRPortPCResolved.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem aligned choices initial xs states u w past :
 RFObservation.logged choices initial xs states (u::w::past) ->
 ordered (w::past) ->
 Store.acc 19147%num u=head w /\
 C.fit (Fuint 64) (Store.acc 8988%num u)=C.fit (Fuint 64) (Store.acc 11601%num u).
Proof.
 move=> Log [Old En].
 have Earlier:RFJointPC.cursor (w::past)=Some (head w):=Logic.eq_trans (cursor _ Old) En.
 have Ref:=RFJointPC.reference _ _ _ _ _ _ _ Log Earlier.
 have [p [prev [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [p1 [prev1 [i1 [wv [AtX [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 subst u w.
 have Commit:=CommitPCContract.CommitPCContract.commit_pc_two_views _ _ _ _ _ _ _ _ wv uv.
 have Arch:=path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap uv) _ _ _ _ RFJointPC.ref_path.
 unfold lane_store in Commit,Ref |- *.
 split;first by rewrite Ref /head pc_fit.
 by rewrite Commit -Arch Ref.
Qed.
Lemma back {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1) (u:edge_view choices p2 s1 i2 s2):
 is_zero (Store.acc 11610%num (lane_store u))=false ->
 Store.acc 8319%num (lane_store w)=Store.acc 76112%num (lane_store v).
Proof.
 move=> On.
 have [Pulse _]:=EventPortCommit.EventPortCommit.commit_capture v w u On.
 have WB:=WBUPCContract.WBUPCContract.wbu_pc_two_views _ _ _ _ _ _ _ _ v w Pulse.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have EX:=path_value Snap _ _ _ _ RFJointPC.ex_path.
 have Exec:=path_value Snap _ _ _ _ PCPortQueue.PCPortQueue.execute.
 have Back:=path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap w) _ _ _ _ PCPortQueue.PCPortQueue.wb.
 unfold lane_store in WB |- *.
 by rewrite Back WB Exec EX !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Import CSRPortModeTime.CSRPortModeTime CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.
Definition origin choices start path (_ _:C.circuit_state) final x y :=
 active y 11610%num=true -> active y 19315%num=true ->
 forall w past, RFObservation.logged choices start path final (y::w::x::past) ->
 ordered (w::x::past).
Definition target (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y :=
 active y 11610%num=true -> active y 19315%num=true ->
 Store.acc 19147%num y=run_binop Bcat 25 39
   (Store.acc (if active x 77999%num then 78026%num else 78023%num) x) (Store.acc 76034%num x).
Theorem match_pc choices inputs :
 windows choices inputs (origin choices) -> windows choices inputs target.
Proof.
 move=> Source start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Live Fault.
 have Raw:=Source _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Live Fault.
 unfold ProtocolRun.initial_run in Init.
 have [st [_ [_ History]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [past [Log _]]:=RFObservation.from_history _ _ _ _ _ History.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Log EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ i1 s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ i2 s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have Ordered:=Raw (lane_store w) past D.
 have On:is_zero (Store.acc 11610%num (lane_store u))=false.
 { unfold active in Live. by move:Live;case:(is_zero _). }
 have [Right _]:=aligned _ _ _ _ _ _ _ D Ordered.
 rewrite /head (back v w u On) in Right.
 exact (Logic.eq_trans Right (CSRPortTrapPC.CSRPortTrapPC.high (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v))).
Qed.
Print Assumptions match_pc.
Print Assumptions aligned.
End CSRPortPCResolvedViews.
