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
 MemoryReportReadCapture MemoryReportReadPreserve MemoryReportReadAdvance MemoryReportReadStable
 MemoryReportFlagBoolean RFPortJointReadPrior RFPortJointBusyOrigin RFPortJointTokenFirst.
Module RFJointReadFlag.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointReadPrior.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition paired x:=Store.acc 13%num x=[::true] ->
 is_zero (Store.acc 1808%num x)=false ->
 Store.acc 80458%num x=[::false;true].
Lemma early x : paired x -> Store.acc 13%num x=[::true] ->
 Store.acc 80458%num x<>[::false;true] ->
 is_zero (Store.acc 1808%num x)=true.
Proof.
 move=> P Flag NotWaiting. case H:(is_zero _);first reflexivity.
 exfalso. exact (NotWaiting (P Flag H)).
Qed.
Theorem advance choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero (Store.acc 2%num (lane_store view))=true ->
 waiting (C.next_registers (view_state view)) ->
 (Store.acc 80196%num (lane_store view)=[::true] ->
  Store.acc 1835%num (lane_store view)=[::true]) ->
 (waiting (lane_store view) -> Store.acc 13%num (lane_store view)=[::true]) ->
 paired (lane_store view) ->
 Store.acc 13%num (C.next_registers (view_state view))=[::true].
Proof.
 move=> Init Exec Reset Next Request Prior Pair.
 have [Idle|[VM|[Current After]]]:=source choices init start xs _ _ _ _ view Init Exec Next.
 - have [_ [Issue _]]:=RFJointTokenFirst.capture choices init start xs _ _ _ _ view Init Exec Idle (busy _ Next).
   have Read:is_zero (Store.acc 1835%num (lane_store view))=false by rewrite (Request Issue).
   have [b B]:=MemoryReportFlagBoolean.MemoryReportFlagBoolean.current_bit choices true init start xs Init _ _ _ _ view Exec.
   change (Store.acc 13%num (lane_store view)=[::b]) in B.
   destruct b.
   + have Quiet:=early _ Pair B ltac:(rewrite Idle;discriminate).
     exact (MemoryReportReadAdvance.MemoryReportReadAdvance.advance choices init start xs _ _ _ _ view Init Exec Reset Quiet (or_introl Read)).
   + exact (MemoryReportReadCapture.MemoryReportReadCapture.first_request choices init start xs _ _ _ _ view Init Exec Reset B Read).
 - have Saved:=Prior (or_introl VM).
   have Quiet:=early _ Pair Saved ltac:(rewrite VM;discriminate).
   have High:is_zero (Store.acc 80458%num (lane_store view))=false by rewrite VM.
   exact (MemoryReportReadPreserve.MemoryReportReadPreserve.busy choices init start xs _ _ _ _ view Init Exec Reset Quiet High Saved).
 - exact (MemoryReportReadStable.MemoryReportReadStable.waiting choices init start xs _ _ _ _ view Init Exec Reset Current After (Prior (or_intror Current))).
Qed.
Print Assumptions advance.
End RFJointReadFlag.
