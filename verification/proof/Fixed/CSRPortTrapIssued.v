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
 CSRPortModeTime CSRPortTrapPC RFPortRun RFPortObservation RFPortJointPCAtCommit RFPortJointPCStream.
Module CSRPortTrapIssued.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortDecode.CSRPortDecode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition origin choices start path (_ _:C.circuit_state) final x y :=
 active y 11610%num=true -> active y 19315%num=true ->
 forall w past, RFObservation.logged choices start path final (y::w::x::past) ->
 exists issue,RFJointPCAtCommit.ordered w x past issue.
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
 have [issue Ordered]:=Raw (lane_store w) past D.
 have On:is_zero (Store.acc 11610%num (lane_store u))=false.
 { unfold active in Live. by move:Live;case:(is_zero _). }
 have [Left [Right _]]:=RFJointPCAtCommit.actual _ _ _ _ _ _ _ _ _ D On Ordered.
 rewrite -Left in Right.
 exact (Logic.eq_trans Right (CSRPortTrapPC.CSRPortTrapPC.high (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v))).
Qed.
Print Assumptions match_pc.
End CSRPortTrapIssued.
