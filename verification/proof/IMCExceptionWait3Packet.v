From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCWait3CursorStep IMCIdleWaitingCursor IMCPCActualSuccessorLedger.
Module IMCExceptionWait3Packet.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.
Import IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.
Local Opaque lo_module_0_stmts lo_module_0_ports TE.vtyp Store.acc LoFormalCircuit.LoFormalCircuit.eval_module.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (reset_sample:seq (VarOrder.T*bits)) (initial:LoCircuit.LoCircuit.circuit_state) (whole:seq (seq (VarOrder.T*bits))).
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
  1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.

(* Continuation packets may themselves begin a crossing instruction.
   Keep the idle-or-waiting mode across every intervening non-capture. *)
Lemma preserve first current anchor :
 safe_span choices initial whole first current ->
 forall cache relay q seed pending,
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole first cache relay q seed pending ->
 IMCIdleWaitingCursor.IMCIdleWaitingCursor.mode choices first q pending anchor ->
 exists c1 r1 q1 p1,
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole current c1 r1 q1 seed p1 /\
 IMCIdleWaitingCursor.IMCIdleWaitingCursor.mode choices current q1 p1 anchor.
Proof.
 move=>Span. induction Span as [current|first before after records Path IH Run Link NoCapture Clear];
   move=>cache relay q seed pending Trace Mode.
 - exists cache,relay,q,pending. exact(conj Trace Mode).
 - have [c1 [r1 [q1 [p1 [At Cursor]]]]]:=IH cache relay q seed pending Trace Mode.
   have [Reset Redirect]:=IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel_false _ Clear.
   have Rst:is_zero(Store.acc 1343%num(point_store choices before))=true.
   { rewrite /point_store (FetchResetAliases.FetchResetAliases.shared_reset(actual choices before))
      -(FetchResetAliases.FetchResetAliases.cache_reset_equal(actual choices before)). exact Reset. }
   have Flush:is_zero(Store.acc 47254%num(point_store choices before))=true.
   { have [_ [F _]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(actual choices before).
     by rewrite /point_store F Redirect. }
   have Idle:is_zero(Store.acc 47215%num(point_store choices before))=true.
   { case H:(is_zero(Store.acc 47215%num(point_store choices before)));first reflexivity.
     exfalso. exact(NoCapture(conj Rst(conj Flush H))). }
   exact(IMCIdleWaitingCursor.IMCIdleWaitingCursor.actual_no_capture_step
     choices reset_sample initial whole before after records c1 r1 q1 seed p1 anchor
     Init Legal Run At Link Cursor Rst Flush Idle).
Qed.

(* In Wait3, the next physical cursor is supplied by the completing
   packet. Its relation to the saved prediction is deliberately unrestricted. *)
Theorem actual_cursor parent child :
 adjacent choices initial whole parent child ->
 Store.acc 51294%num(capture_store parent)=from_nat 2 3 ->
 cell_pc child=low 39(Store.acc 46564%num(capture_store parent)).
Proof.
 move=>Next Waiting.
 destruct Next as [producer [first [captured [records [path [ParentId [ParentStore
   [[Plan] [Span [Run [Capture [ChildId [ChildStore PC]]]]]]]]]]]]].
 destruct Plan as [ledger History [rs RunParent] Link Cap Birth Predicted Sequential].
 rewrite ParentStore in Waiting |- *.
 have [cache [relay [q [seed [pending Trace]]]]]:=
   IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.actual_prefix
     choices reset_sample initial whole producer rs Init Legal RunParent.
 have [c1 [r1 [q1 [p1 [After Realized]]]]]:=
   IMCWait3CursorStep.IMCWait3CursorStep.actual_step choices reset_sample initial whole
    producer first rs cache relay q seed pending Init Legal RunParent Trace Link Cap Waiting.
 have [c2 [r2 [q2 [p2 [Current Mode]]]]]:=
   preserve first captured (Store.acc 46564%num(point_store choices producer))
     Span c1 r1 q1 seed p1 After (or_introl Realized).
 have Address:=IMCIdleWaitingCursor.IMCIdleWaitingCursor.captured_pc
   choices reset_sample initial whole captured records c2 r2 q2 seed p2 _
   Init Legal Run Current Mode Capture.
 by rewrite /cell_pc ChildStore /point_store Address
    ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 39)).
Qed.
End Run.
Print Assumptions preserve.
Print Assumptions actual_cursor.
End IMCExceptionWait3Packet.
